#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$project_dir"

forbidden='sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp'

if rg --hidden --no-ignore -n -w --glob '*.lean' \
    --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' \
    "$forbidden" .; then
  echo "ERROR: forbidden proof construct found in Lean sources." >&2
  exit 1
fi

if rg --hidden --no-ignore -n -w --glob '*.lean' \
    --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' \
    'axiom' .; then
  echo "ERROR: custom axiom declaration found in Lean sources." >&2
  exit 1
fi

lake build
out=$(lake env lean PrintAxioms.lean)
python3 - "$out" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
if len(entries) != 22:
    print(f"ERROR: expected 22 axiom reports, got {len(entries)}", file=sys.stderr)
    sys.exit(1)
for name, ax_str in entries:
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"ERROR: {name} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
        sys.exit(1)
print(f"OK: all {len(entries)} statements verified using only standard Lean foundations.")
PY
