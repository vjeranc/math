import Lean

/-!
Read the pinned lean4export file in topological order. Mathlib supplies
the shared prefix. Every new declaration is sent to Lean's kernel.
No new axioms are permitted. Constructors and recursors are regenerated
by the kernel from inductive blocks, not read in as constants.
-/
open Lean

namespace ReplaySchanuel

abbrev Names := Array Name
abbrev Levels := Array Level
abbrev Exprs := Array Expr

def field (j : Json) (key : String) : Json := (j.getObjVal? key).toOption.get!
def num (j : Json) (key : String) : Nat := ((field j key).getNat?).toOption.get!
def str (j : Json) (key : String) : String := ((field j key).getStr?).toOption.get!
def items (j : Json) (key : String) : Array Json := ((field j key).getArr?).toOption.get!
def names (ns : Names) (j : Json) (key : String) : List Name :=
  (items j key).toList.map fun i => ns[i.getNat?.toOption.get!]!

def binder (j : Json) : BinderInfo :=
  match str j "binderInfo" with
  | "default" => .default
  | "implicit" => .implicit
  | "strictImplicit" => .strictImplicit
  | "instImplicit" => .instImplicit
  | _ => panic! "unknown binder"

def decodeExpr (ns : Names) (ls : Levels) (es : Exprs) (j : Json) : Expr := Id.run do
  if let .ok a := j.getObjVal? "app" then
    return mkApp es[num a "fn"]! es[num a "arg"]!
  if let .ok c := j.getObjVal? "const" then
    return mkConst ns[num c "name"]! ((items c "us").toList.map fun u => ls[u.getNat?.toOption.get!]!)
  if let .ok a := j.getObjVal? "forallE" then
    return mkForall ns[num a "name"]! (binder a) es[num a "type"]! es[num a "body"]!
  if let .ok a := j.getObjVal? "lam" then
    return mkLambda ns[num a "name"]! (binder a) es[num a "type"]! es[num a "body"]!
  if let .ok a := j.getObjVal? "letE" then
    return .letE ns[num a "name"]! es[num a "type"]! es[num a "value"]! es[num a "body"]!
      ((field a "nondep").getBool?.toOption.get!)
  if let .ok a := j.getObjVal? "proj" then
    return mkProj ns[num a "typeName"]! (num a "idx") es[num a "struct"]!
  if let .ok a := j.getObjVal? "bvar" then return mkBVar a.getNat?.toOption.get!
  if let .ok a := j.getObjVal? "sort" then return mkSort ls[a.getNat?.toOption.get!]!
  if let .ok a := j.getObjVal? "natVal" then return mkRawNatLit a.getStr?.toOption.get!.toNat!
  if let .ok a := j.getObjVal? "strVal" then return mkStrLit a.getStr?.toOption.get!
  panic! "unsupported expression"

def decodeLevel (ns : Names) (ls : Levels) (j : Json) : Level := Id.run do
  if let .ok a := j.getObjVal? "param" then return .param ns[a.getNat?.toOption.get!]!
  if let .ok a := j.getObjVal? "succ" then return .succ ls[a.getNat?.toOption.get!]!
  let key := if (j.getObjVal? "max").isOk then "max" else "imax"
  let pair := items j key
  let l := ls[pair[0]!.getNat?.toOption.get!]!
  let r := ls[pair[1]!.getNat?.toOption.get!]!
  return if key == "max" then .max l r else .imax l r

def hints (j : Json) : ReducibilityHints :=
  match (field j "hints").getStr? with
  | .ok "opaque" => .opaque
  | .ok "abbrev" => .abbrev
  | _ => .regular (num (field j "hints") "regular").toUInt32

def decodeDecl (ns : Names) (es : Exprs) (j : Json) : IO (Option Declaration) := do
  if let .ok a := j.getObjVal? "inductive" then
    let types := items a "types"
    let ctors := items a "ctors"
    let first := types[0]!
    let inds := types.toList.map fun t =>
      let is := items t "ctors"
      let cs := is.toList.map fun k =>
        let c := (ctors.find? (fun c => num c "name" == k.getNat?.toOption.get!)).get!
        ({name := ns[num c "name"]!, type := es[num c "type"]!} : Constructor)
      ({name := ns[num t "name"]!, type := es[num t "type"]!, ctors := cs} : InductiveType)
    return some (.inductDecl (names ns first "levelParams") (num first "numParams") inds false)
  if (j.getObjVal? "quot").isOk then return none
  if let .ok a := j.getObjVal? "axiom" then
    unless [`propext, `Classical.choice, `Quot.sound].contains ns[num a "name"]! do
      throw <| IO.userError "unexpected axiom"
    return none
  for tag in ["def","thm","opaque"] do
    if let .ok a := j.getObjVal? tag then
      let name := ns[num a "name"]!
      let cv : ConstantVal := ⟨name,names ns a "levelParams",es[num a "type"]!⟩
      let value := es[num a "value"]!
      let all := names ns a "all"
      if tag == "thm" then return some (.thmDecl ⟨cv,value,all⟩)
      if tag == "opaque" then return some (.opaqueDecl ⟨cv,value,false,all⟩)
      unless str a "safety" == "safe" do throw <| IO.userError "unsafe declaration"
      return some (.defnDecl ⟨cv,value,hints a,.safe,all⟩)
  throw <| IO.userError "unsupported record"

def replay (input : System.FilePath) (env : Environment) : IO Environment := do
  let f ← IO.FS.Handle.mk input .read
  let mut ns : Names := #[.anonymous]
  let mut ls : Levels := #[.zero]
  let mut es : Exprs := Array.emptyWithCapacity 37000000
  -- Exports combine the private namespaces of thousands of separate modules.
  -- Work directly in the kernel, as Lean.Kernel.Environment.replay does.
  let mut env := env.toKernelEnv
  let mut count := 0
  let start ← IO.monoMsNow
  let _ ← f.getLine
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let .ok j := Json.parse line | throw <| IO.userError "invalid JSON"
    if let .ok idx := j.getObjVal? "ie" then
      unless idx.getNat?.toOption == some es.size do throw <| IO.userError "expression index"
      let e := decodeExpr ns ls es j
      es := es.push e
      if es.size % 1000000 == 0 then
        IO.eprintln s!"{es.size} expressions, {count} checked declarations in {(← IO.monoMsNow)-start} ms"
    else if let .ok idx := j.getObjVal? "in" then
      unless idx.getNat?.toOption == some ns.size do throw <| IO.userError "name index"
      if let .ok s := j.getObjVal? "str" then
        ns := ns.push (.str ns[num s "pre"]! (str s "str"))
      else
        let a := field j "num"
        ns := ns.push (.num ns[num a "pre"]! (num a "i"))
    else if let .ok idx := j.getObjVal? "il" then
      unless idx.getNat?.toOption == some ls.size do throw <| IO.userError "level index"
      ls := ls.push (decodeLevel ns ls j)
    else if let some d ← decodeDecl ns es j then
      let n := d.getTopLevelNames.head!
      if (env.find? n).isSome then continue
      match env.addDeclCore 0 0 d none with
      | .ok checked =>
        env := checked
        count := count + 1
      | .error ex =>
        throw <| IO.userError s!"kernel rejected {n}: {← ex.toMessageData {} |>.toString}"
  unless (env.find? `OAI.NumberTheory.Transcendence.schanuel).isSome do
    throw <| IO.userError "Schanuel theorem missing"
  IO.eprintln s!"Lean kernel accepted {count} additional declarations"
  return .ofKernelEnv env

end ReplaySchanuel

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw <| IO.userError "expected input.ndjson output.olean"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let checked ← ReplaySchanuel.replay input (env.setMainModule `VerifiedSchanuel)
  writeModule checked output
