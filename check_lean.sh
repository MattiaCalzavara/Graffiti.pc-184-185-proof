#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp185=$(mktemp -d)
trap 'rm -rf -- "$tmp185"' EXIT
lean --version
lake build --wfail
printf '%s\n' 'import Common184185' '#print axioms Common184185.refute184' '#print axioms Common184185.refute185' | lake env lean --stdin
lake env lean --run DumpEdges.lean > "$tmp185/lean.edges"
awk '!/^#/ && NF {if (rows++) print $1, $2}' counterexamples/original42.edges > "$tmp185/file.edges"
diff "$tmp185/file.edges" "$tmp185/lean.edges"
printf 'Lean adjacency agrees with the supplied edge list (%s edges).\n' "$(wc -l < "$tmp185/lean.edges" | tr -d ' ')"
lake env leanchecker --fresh -v Common184185
cat > "$tmp185/config.json" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": ["Common184185.refute184", "Common184185.refute185"],
  "pp_options": {"proofs": false},
  "print_success_message": true
}
JSON
lake env leanexport Common184185 -- Common184185.refute184 Common184185.refute185 |
  lake env nanoda_bin "$tmp185/config.json"
