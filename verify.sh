#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if grep -Enw 'sorry|admit|axiom|sorryAx|native_decide|unsafe' Common184185.lean Common184185/*.lean DumpEdges.lean; then
  exit 1
fi
./check_lean.sh
python3 -B - <<'PY'
import json, sys
from pathlib import Path
sys.path.insert(0, 'computational')
from investigate import certificates
actual = json.loads(json.dumps(certificates()))
if actual != json.loads(Path("results/certificates.json").read_text()):
    raise SystemExit("Certificate differs from archived values")
for name, row in actual.items():
    print(name, "order", row["n"], "margins", row["184"]["margin"], row["185"]["margin"])
PY
python3 -B - <<'PYTHON'
from hashlib import sha256
from pathlib import Path
for line in Path("results/paper-sha256.txt").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source or PDF differs from the verified build: {name}")
PYTHON
cmp paper/Calzavara_Graffiti_pc_184-185_Counterexamples.pdf docs/Calzavara_Graffiti_pc_184-185_Counterexamples.pdf
cmp paper/note.tex docs/note.tex
cmp results/lean-nanoda.txt docs/verification.txt
cmp results/certificates.json docs/certificates.json
tar -xzOf docs/arxiv-source.tar.gz note.tex | cmp - paper/note.tex
python3 -B computational/check_site.py
