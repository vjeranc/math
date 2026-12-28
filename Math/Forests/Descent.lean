import Math.Forests.PaddedCore

/-!
# Descent for padded cores

The transpose of a nonempty core has a prescribed final tree. Counting
nodes at opposite ends rules out two or more preceding trees. The two
remaining cases give the base and recursive branches of `descent_step_shape`.
-/

namespace Forests.Tree

theorem hForest_eq_tList_W (cs : List Tree) (n : Nat) :
    hForest [.node cs, .node (A n)] = tList (W cs ++ [.node (A (n + 1))]) := by
  unfold hForest W;
  simp +decide [ ← r_node_tList_A ];
  simp +decide [ tList, rList ]

theorem W_cs_eq_of_hForest {cs : List Tree} {n : Nat}
    (hhf : hForest [.node cs, .node (A n)] = [.node cs, .node (A n)]) :
    W cs ++ [.node (A (n + 1))] = .node (leaf :: tList (A n)) :: tList cs := by
  have h_tList_eq : tList (W cs ++ [.node (A (n + 1))]) = tList (.node (tList [.node (A n)]) :: tList cs) := by
    rw [ ← hForest_eq_tList_W ];
    unfold tList; aesop;
  convert congr_arg tList h_tList_eq using 1;
  · exact (tList_involutive _).symm
  · simp +decide [ tList ]

theorem rList_fixed_head_eq_r_last {cs : List Tree} (hne : cs ≠ [])
    (hr : rList cs = cs) :
    cs.head hne = r (cs.getLast hne) := by
  have h := rList_head_eq_r_last cs hne
  simp only [hr] at h; exact h

theorem nodeCount_head_eq_last_of_palindrome {cs : List Tree} (hne : cs ≠ [])
    (hr : rList cs = cs) :
    nodeCount (cs.head hne) = nodeCount (cs.getLast hne) := by
  have h_head_last : cs.head hne = r (cs.getLast hne) := by
    exact rList_fixed_head_eq_r_last hne hr
  rw [ h_head_last, nodeCount_r ]

theorem tList_head_eq {a : Tree} {as : List Tree} :
    (tList (a :: as)).head (tList_ne_nil_of_ne_nil (List.cons_ne_nil a as))
    = .node (tList as) := by
  cases a;
  cases ‹List Tree› <;> simp +decide [ tList ]

theorem tList_tail_eq {a : Tree} {as : List Tree} :
    (tList (a :: as)).tail = tList a.children := by
  cases a; simp +decide [ tList ]

theorem primInner_node_singleton_ne {x : Tree} (hx : x ≠ leaf) :
    primInner (.node [x]) ≠ .node [x] := by
  by_contra h_contra
  have h_contra' : primInner x = .node [x] := by
    cases x ; simp_all +decide;
    cases h : primChildrenRaw ‹_› <;> simp_all +decide [ squeezeOuter ];
    · cases h_contra;
      contradiction;
    · unfold contractRoot at * ; aesop;
  exact absurd h_contra' ( by exact no_primInner_wrap x |> fun h => by aesop )

theorem descent_base_shape (n : Nat) (cs : List Tree)
    (hr_cs : rList cs = cs) (_hcs_ne : cs ≠ [])
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_len : (tList cs).dropLast = []) :
    .node cs = baseCore n ∧ rList (A (n + 2)) = A (n + 2) := by
  have ht := List.dropLast_append_getLast htcs_ne
  rw [hds_len, hlast, List.nil_append] at ht
  have he : .node cs = baseCore n := by
    rw [baseCore, ht, tList_involutive]
  refine ⟨he, ?_⟩
  have hr : r (baseCore n) = baseCore n := by rw [← he, r_node, hr_cs]
  have hp : node (A (n + 2)) = baseCore n := (r_node_tList_A (n + 1)).symm.trans hr
  apply node.inj
  rw [← r_node, hp, hr]

theorem descent_base (n : Nat) (cs : List Tree)
    (hr_cs : rList cs = cs) (_hcs_ne : cs ≠ [])
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_len : (tList cs).dropLast = []) :
    nodeCount (.node cs) = n + 3 /\ rList (A (n + 2)) = A (n + 2) := by
  obtain ⟨he, hr⟩ := descent_base_shape n cs hr_cs _hcs_ne htcs_ne hlast hds_len
  exact ⟨he.symm ▸ size_baseCore n, hr⟩

theorem descent_leaf_sub_false (n : Nat) (cs : List Tree)
    (hprim : Prim (.node [.node cs, .node (A n)]))
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_len : (tList cs).dropLast = [leaf]) :
    False := by
  have htcs : tList cs = [leaf, .node (A (n + 1))] := by
    rw [ ← List.dropLast_append_getLast htcs_ne ] ; aesop;
  have hcs : cs = tList [leaf, .node (A (n + 1))] := by
    rw [ ← htcs ];
    exact (tList_involutive cs).symm
  have h_primInner : primInner (.node cs) ≠ .node cs := by
    rw [ hcs, tList_cons_leaf ];
    apply primInner_node_singleton_ne;
    exact ne_of_apply_ne ( fun x => x.children ) ( by simp +decide );
  simp_all [squeezeOuter]

theorem descent_recursive_r_helper {n : Nat} {cs : List Tree} {sub : Tree}
    (hcs_eq : cs = tList [sub, .node (A (n + 1))])
    (hhf : tList (rList (tList [.node cs, .node (A n)])) = [.node cs, .node (A n)])
    (_hsub_ne : sub ≠ leaf) : r sub = sub := by
  have := @W_cs_eq_of_hForest; simp_all +decide [ hForest ] ;
  specialize this hhf; simp_all +decide [ tList, W ] ;

private theorem primList_two_eq {a b : Tree} :
    primList [a, b] = [primInner a, primInner b] := by
  simp [squeezeOuter, squeezeMid]

private theorem primInner_eq_of_Prim_two {a b : Tree}
    (h : Prim (.node [a, b])) : primInner a = a ∧ primInner b = b := by
  have h1 : Tree.node (primList [a, b]) = Tree.node [a, b] := h
  have h2 : primList [a, b] = [a, b] := Tree.node.inj h1
  rw [primList_two_eq] at h2
  exact ⟨(List.cons.inj h2).1, (List.cons.inj (List.cons.inj h2).2).1⟩

private theorem cs_length_ge_two {sub : Tree} {n : Nat}
    (hsub_ne : sub ≠ leaf) : (tList [sub, .node (A (n + 1))]).length ≥ 2 := by
  rcases sub with ( _ | ⟨ _ | sub ⟩ ) <;> norm_num [ tList ] at *

private theorem primList_length_ge_two {ts : List Tree} (h : ts.length ≥ 2) :
    (primList ts).length ≥ 2 := by
  rcases ts with ( _ | ⟨ a, _ | ⟨ b, ts ⟩ ⟩ ) <;> simp_all +decide;
  unfold squeezeOuter; simp +arith +decide;
  exact List.length_pos_iff.mpr ( squeezeMid_ne_nil_of_cons _ _ )

private theorem contractRoot_of_length_ge_two {ts : List Tree} (h : ts.length ≥ 2) :
    contractRoot ts = ts := by
  cases h' : ts <;> simp_all +decide;
  induction ‹List Tree› <;> simp_all +decide [ contractRoot ]

private theorem primList_eq_of_contractRoot_eq_length_ge_two
    {cs : List Tree} (h_cr : contractRoot (primList cs) = cs) (h_len : cs.length ≥ 2) :
    primList cs = cs := by
  convert h_cr using 1;
  exact Eq.symm ( contractRoot_of_length_ge_two ( by simpa using primList_length_ge_two h_len ) )

theorem descent_recursive_prim_helper {n : Nat} {cs : List Tree} {sub : Tree}
    (hcs_eq : cs = tList [sub, .node (A (n + 1))])
    (hprim : Prim (.node [.node cs, .node (A n)]))
    (hsub_ne : sub ≠ leaf) : Prim (.node [sub, .node (A (n + 1))]) := by
  have ⟨h_pi_cs, _⟩ := primInner_eq_of_Prim_two hprim
  rw [primInner_node] at h_pi_cs
  have h_cr : contractRoot (primList cs) = cs := Tree.node.inj h_pi_cs
  have h_cs_len : cs.length ≥ 2 := by rw [hcs_eq]; exact cs_length_ge_two hsub_ne
  have h_pl_eq : primList cs = cs := primList_eq_of_contractRoot_eq_length_ge_two h_cr h_cs_len
  show prim (.node [sub, .node (A (n + 1))]) = .node [sub, .node (A (n + 1))]
  simp only [prim]
  congr 1
  have h_tList_inj : Function.Injective tList := by
    intro a b hab; have := congrArg tList hab; simp at this; exact this
  apply h_tList_inj
  rw [← primList_tList, ← hcs_eq, h_pl_eq, hcs_eq]

theorem descent_recursive (n : Nat) (cs : List Tree) (sub : Tree)
    (hr_cs : rList cs = cs)
    (hhf : hForest [.node cs, .node (A n)] = [.node cs, .node (A n)])
    (hprim : Prim (.node [.node cs, .node (A n)]))
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_len : (tList cs).dropLast = [sub])
    (hsub_ne : sub ≠ leaf) :
    FullPaddedCore (n + 1) sub /\ nodeCount (.node cs) = nodeCount sub + n + 3 := by
  have hcs_eq : cs = tList [sub, .node (A (n + 1))] := by
    have hcs_eq : tList cs = [sub, .node (A (n + 1))] := by
      rw [← List.dropLast_append_getLast htcs_ne]; aesop
    rw [← hcs_eq, tList_involutive cs]
  have hsub_r : r sub = sub := descent_recursive_r_helper hcs_eq (by unfold hForest at hhf; exact hhf) hsub_ne
  have hsub_prim : Prim (.node [sub, .node (A (n + 1))]) := descent_recursive_prim_helper hcs_eq hprim hsub_ne
  constructor
  · exact ⟨hsub_r, by unfold hForest; aesop, hsub_prim⟩
  · rw [hcs_eq]
    exact size_liftCore n sub

theorem descent_recursive_shape (n : Nat) (cs : List Tree) (sub : Tree)
    (hr_cs : rList cs = cs)
    (hhf : hForest [.node cs, .node (A n)] = [.node cs, .node (A n)])
    (hprim : Prim (.node [.node cs, .node (A n)]))
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_len : (tList cs).dropLast = [sub])
    (hsub_ne : sub ≠ leaf) :
    sub ≠ leaf ∧ FullPaddedCore (n + 1) sub ∧ .node cs = liftCore n sub := by
  have hcs_eq : cs = tList [sub, .node (A (n + 1))] := by
    have hcs_eq : tList cs = [sub, .node (A (n + 1))] := by
      rw [← List.dropLast_append_getLast htcs_ne]; aesop
    rw [← hcs_eq, tList_involutive cs]
  have hrec := descent_recursive n cs sub hr_cs hhf hprim htcs_ne hlast hds_len hsub_ne
  exact ⟨hsub_ne, hrec.1, by rw [hcs_eq]; rfl⟩

theorem descent_no_ge2 (n : Nat) (cs : List Tree) (d1 d2 : Tree) (ds_rest' : List Tree)
    (hr_cs : rList cs = cs)
    (hprim : Prim (.node [.node cs, .node (A n)]))
    (htcs_ne : tList cs ≠ [])
    (hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)))
    (hds_init_pal : rList (tList cs).dropLast = (tList cs).dropLast)
    (hds_len : (tList cs).dropLast = d1 :: d2 :: ds_rest') :
    False := by
  have hsplit := List.dropLast_append_getLast htcs_ne
  rw [hds_len, hlast] at hsplit
  have hpal : rList (d1 :: d2 :: ds_rest') = d1 :: d2 :: ds_rest' := by
    rw [← hds_len, hds_init_pal]
  -- The first tree is no larger than the remainder of this palindrome.
  have hbound := nodeCount_head_rList_le (a := d1) (List.cons_ne_nil d2 ds_rest')
  simp only [hpal, List.head_cons] at hbound
  cases d1 with
  | node bs =>
    let ys := (d2 :: ds_rest') ++ [node (A (n+1))]
    have hcs : cs = node (tList ys) :: tList bs := by
      rw [← tList_involutive cs, ← hsplit]
      simp only [List.cons_append, tList, ys]
    have hne : bs ≠ [] := by
      intro hb
      subst bs
      have hi := (primInner_eq_of_Prim_two hprim).1
      rw [hcs, tList_nil] at hi
      have hy : ys ≠ [] := by simp [ys]
      exact primInner_node_singleton_ne
        (fun h => tList_ne_nil_of_ne_nil hy (node.inj h)) hi
    -- In the transposed forest its children would have to contain a tree
    -- as large as the entire remainder, plus the padding and a root.
    rw [hcs] at hr_cs
    have hc := nodeCount_head_rList_le (a := node (tList ys)) (tList_ne_nil_of_ne_nil hne)
    simp only [hr_cs, List.head_cons, nodeCount_unfold, forestSize_tList] at hc
    rw [nodeCount_unfold] at hbound
    unfold ys at hc
    rw [forestSize_append] at hc
    omega

theorem descent_step_shape (n : Nat) (core : Tree)
    (hFC : FullPaddedCore n core) (hne : core ≠ leaf) :
    (core = baseCore n ∧ rList (A (n + 2)) = A (n + 2)) ∨
    (∃ sub, sub ≠ leaf ∧ FullPaddedCore (n + 1) sub ∧ core = liftCore n sub) := by
  obtain ⟨hr_core, hhf, hprim⟩ := hFC
  obtain ⟨cs, rfl⟩ : ∃ cs, core = .node cs := ⟨core.children, by cases core; rfl⟩
  have hcs_ne : cs ≠ [] := by intro h; subst h; exact hne rfl
  have hr_cs : rList cs = cs := by
    have := congrArg Tree.children hr_core; simp [Tree.r] at this; exact this
  have hWeq := W_cs_eq_of_hForest hhf
  have htcs_ne : tList cs ≠ [] := tList_ne_nil_of_ne_nil hcs_ne
  have hlast : (tList cs).getLast htcs_ne = .node (A (n + 1)) := by
    replace hWeq := congr_arg List.reverse hWeq ; simp_all +decide [ List.reverse_append ];
    cases h : ( tList cs ).reverse <;> cases h' : ( W cs ).reverse <;> simp_all +decide [ List.getLast ]
  have hds_init_pal : rList (tList cs).dropLast = (tList cs).dropLast := by
    unfold W at hWeq;
    rw [ ← List.dropLast_append_getLast htcs_ne ] at hWeq ; simp_all +decide [ rList ]
  rcases hds_len : (tList cs).dropLast with _ | ⟨d₁, ds_rest⟩
  · exact Or.inl (descent_base_shape n cs hr_cs hcs_ne htcs_ne hlast hds_len)
  · rcases ds_rest with _ | ⟨d₂, ds_rest'⟩
    · by_cases hd₁_leaf : d₁ = leaf
      · exact absurd (descent_leaf_sub_false n cs hprim htcs_ne hlast (by rw [hds_len, hd₁_leaf])) False.elim
      · exact Or.inr ⟨d₁, descent_recursive_shape n cs d₁ hr_cs hhf hprim htcs_ne hlast hds_len hd₁_leaf⟩
    · exact absurd (descent_no_ge2 n cs d₁ d₂ ds_rest' hr_cs hprim htcs_ne hlast hds_init_pal hds_len) False.elim

theorem descent_step (n : Nat) (core : Tree)
    (hFC : FullPaddedCore n core) (hne : core ≠ leaf) :
    (nodeCount core = n + 3 ∧ rList (A (n + 2)) = A (n + 2)) ∨
    (∃ sub, FullPaddedCore (n + 1) sub ∧ nodeCount core = nodeCount sub + n + 3) := by
  rcases descent_step_shape n core hFC hne with ⟨rfl, h⟩ | ⟨sub, _, h, rfl⟩
  · exact .inl ⟨size_baseCore n, h⟩
  · exact .inr ⟨sub, h, size_liftCore n sub⟩

/-- Descending to the base recovers both the return index and the exact core. -/
theorem core_of_descent (n : ℕ) (core : Tree) (h : FullPaddedCore n core) (hne : core ≠ leaf) :
    ∃ d : ℕ, rList (A (n+d+2)) = A (n+d+2) ∧ core = returnCore n d := by
  rcases descent_step_shape n core h hne with ⟨rfl, hr⟩ | ⟨sub, hs, hp, eq⟩
  · exact ⟨0, hr, rfl⟩
  · obtain ⟨d, hr, he⟩ := core_of_descent (n+1) sub hp hs
    refine ⟨d+1, ?_, ?_⟩
    · rw [show n+(d+1)+2 = n+1+d+2 by omega]
      exact hr
    · rw [eq, he, returnCore]
termination_by nodeCount core
decreasing_by rw [eq, size_liftCore]; omega

end Forests.Tree
