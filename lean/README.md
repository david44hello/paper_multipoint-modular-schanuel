# Multi-Point Modular Schanuel (Lean 4)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_multipoint-modular-schanuel).

This folder formalizes 22 statements in Lean 4 (`v4.35.0`) using only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom foundational declarations in `lean/` (the sibling `comparator/Challenge/Statements.lean` intentionally holds 22 `sorry` placeholders for `lake comparator`): 9 algebraic and numerical implications with no extra input structures from Sections 2--5 and 7 (Lemma 2.1 given homothety equations (2.2), Minkowski's mod-4 torsion-freeness core of Lemma 2.3, kernel splitting and necessary translation constraints of Lemma 3.2 given a lifted dilation and scalar-closed kernel, Lemma 3.6's spurious-branch cancellation algebra, the numerical rank-tally and binomial Hilbert bounds of Lemma 4.3, Theorem 4.6's contact-vs-Hilbert contradiction arithmetic, and the abstract induction recurrences of Theorems 5.7 and 1.7), together with 13 conditional headline implications from Sections 1 and 6 (Lemmas 6.1 and 6.2(3), Theorems 1.1, 1.2(a)--(b), 1.3(a)--(c) over both `Qbar` and `ℚ`, Corollary 1.4, Theorem 1.5, Corollary 1.6, and Remark 6.4 assuming compatible Legendre scaling data in part 1). Every external classical result (`ClassicalModularTheory`), December 2026 preprint input (`OpenAISchanuelInput`, `[OAI-S]` Theorem 1.1), and unformalized open paper step (`OpenPaperLemma62` and `Main1PaperEngine`) is passed explicitly as a named hypothesis structure; the geometric, mixed-Hodge, Mumford--Tate, and period-monodromy proofs of Sections 2--5 and 7 remain unformalized.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact claim-by-claim map, hypothesis sources, and verification summary.

## How to verify

Install Lean 4 (`v4.35.0`) via `elan` and fetch Mathlib dependencies (`lake exe cache get`), then run:

```bash
./scripts/check.sh
```

Expected final output:

```text
OK: all 22 statements verified using only standard Lean foundations.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
