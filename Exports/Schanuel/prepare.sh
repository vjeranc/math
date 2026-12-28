#!/usr/bin/env bash
# Produce the external Lean module from the pinned proof export.
set -euo pipefail
cd "$(dirname "$0")/../.."
ulimit -s 262144
dir=.lake/schanuel
out=.lake/build/lib/lean/VerifiedSchanuel.olean
mkdir -p "$dir" "$(dirname "$out")"
sha=b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556
archive=$dir/Schanuel.solution.ndjson.zst
url=https://math.mit.edu/~drew/schanuel/exports/Schanuel.solution.ndjson.zst
inputs=$( { sha256sum lean-toolchain lake-manifest.json Exports/Schanuel/ReplaySchanuel.lean; echo "$sha"; } | sha256sum)
if [[ -f "$dir/inputs" && -f "$dir/module.sha256" && $(cat "$dir/inputs") == "$inputs" ]] &&
    sha256sum -c --status "$dir/module.sha256"; then
    echo "Schanuel module matches the previous kernel replay"
    exit 0
fi
lake build replaySchanuel
tmp=$(mktemp -d "$dir/replay.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
if [[ ! -s "$archive" ]]; then
    curl -fsSL --retry 3 "$url" -o "$tmp/proof.zst"
    mv "$tmp/proof.zst" "$archive"
fi
zstd -qd "$archive" -o "$tmp/proof.ndjson"
echo "$sha  $tmp/proof.ndjson" | sha256sum -c -
lake env .lake/build/bin/replaySchanuel "$tmp/proof.ndjson" "$tmp/VerifiedSchanuel.olean"
mv "$tmp/VerifiedSchanuel.olean" "$out"
sha256sum "$out" > "$dir/module.sha256"
echo "$inputs" > "$dir/inputs"
