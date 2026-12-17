# Comparator Inputs — Multi-Point Modular Schanuel

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

This directory contains the challenge statement file (`Challenge/Statements.lean`, matching `lean/ModularSchanuel/Paper/Statements.lean` byte-for-byte on every signature with proof bodies replaced by `sorry`) and `comparator.json` configuring `lake comparator` for all 22 target theorems under `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.

To run in an isolated copy of `lean/` with populated `.lake/packages`:
1. Copy `Challenge/Statements.lean` to `ModularSchanuel/Challenge/Statements.lean` (adjusting `namespace` to `ModularSchanuel.Paper` — already matched) and copy `comparator.json` to the project root.
2. Run `lake comparator` (standard) and `lake comparator --paranoid` (all bundled external checkers).
