# What to Read — Multi-Point Modular Schanuel Lean 4 Assessment

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## 1. What Is Proved

All 22 target theorems in `lean/ModularSchanuel/Paper/Statements.lean` are proved with zero `sorry` in `lean/` (the sibling `comparator/Challenge/Statements.lean` intentionally holds 22 `sorry` placeholders for `lake comparator`) and zero custom foundational declarations (`propext`, `Classical.choice`, `Quot.sound` only; inspect via `lake env lean PrintAxioms.lean`).

### Nine Algebraic and Numerical Implications (no extra input structures)
1. **Lemma 2.1 (`lem_2_1_per_eis`):** Universal period--Eisenstein algebraic-closure and transcendence-degree equivalence over `Qbar`, assuming the Legendre `j_Leg` and homothety identities (2.2) as explicit binders.
2. **Lemma 2.3 core (`lem_2_3_minkowski_mod4`):** Minkowski's mod-4 torsion-freeness of `ker(GL_d(ℤ) → GL_d(ℤ/4ℤ))` for all `d`.
3. **Lemma 3.2 core (`lem_3_2_levi_splitting`):** Kernel splitting (`U_H = U_ab ⊕ U_tor`) and necessary translation constraints in `G_amb(F) ⋉ (V_ab ⊕ F^r)` over any characteristic-zero field `F`, given a lifted dilation `h₀ ∈ H` and a scalar-closed unipotent kernel (does not prove lift existence or full subgroup classification).
4. **Lemma 3.6 core (`lem_3_6_spurious_branch`):** Spurious-branch lowest-`V`-coefficient elimination algebra over any field `K`.
5. **Lemma 4.3(2) numerical tally (`lem_4_3_rank_tally`):** Numerical tangent-rank dimension tally alone.
6. **Lemma 4.3(3) numerical bound (`lem_4_3_hilbert_bound`):** Numerical uniform binomial Hilbert lower bound `C(d + h, h) ≥ d^h / h! ≥ d^h / d_amb!` alone.
7. **Theorem 4.6 core (`thm_4_6_transfer_contradiction`):** Numerical contact-vs-Hilbert contradiction arithmetic selecting `L₀ ≥ 1` and `d ≥ 2`.
8. **Theorem 5.7 recurrence (`thm_5_7_induction`):** Abstract multi-factor dimension-peeling induction recurrence alone (not geometric rank).
9. **Theorem 1.7 recurrence (`thm_1_7_split_induction`):** Abstract split elliptic-path Steps 1--2 induction recurrence alone (not geometric rank).

### Thirteen Conditional Headline Implications (Sections 1 and 6)
- **Lemma 6.1 (`lem_6_1_ramanujan`):** Proved given `ClassicalModularTheory` alone (differentiates `j` twice on `ℍ` using Mathlib `deriv` and Ramanujan's ODEs, proving both `ℚ`-field equalities).
- **Lemma 6.2(3) (`lem_6_2_FM_CM`):** Proved given `ClassicalModularTheory` and open paper step `OpenPaperLemma62`.
- **Theorem 1.1 (`thm_1_1_main1`) & Theorem 1.2(a)--(b) (`thm_1_2_main2_MSCD`, `thm_1_2_main2_MSC`):** Proved given `ClassicalModularTheory` and open paper step `Main1PaperEngine` (both `j`-derivative and `q`-derivative conventions, with `c*` counted after excluding `j = 0, 1728`).
- **Theorem 1.3(b)--(c) (`thm_1_3_main3_b`, `thm_1_3_main3_c`, `thm_1_3_main3_c_rat`):** Bertrand's Conjectures 3.24 and 3.25 (including arbitrary rank `r ≤ m`, arbitrary logarithm branches, exact unique coprime `(a, b)`, exact root-of-unity order `e`, primitive level `s = e²ab`, and standalone `ℚ`-irreducibility without assuming `Qbar`-irreducibility), proved given `ClassicalModularTheory`, `OpenAISchanuelInput` (`[OAI-S]` Theorem 1.1), and open paper step `Main1PaperEngine`.
- **Theorem 1.3(a) (`thm_1_3_main3_a`), Corollary 1.4 (`cor_1_4_five_constants`), Theorem 1.5 (`thm_1_5_main4`), Corollary 1.6 (`cor_1_6_e2_zeros`), and Remark 6.4 (`rem_6_4_sebbar`, assuming compatible Legendre scaling data `(lam, κ)` in part 1):** Proved given `ClassicalModularTheory` and open paper steps `OpenPaperLemma62` and `Main1PaperEngine`.

## 2. Explicit Hypotheses & Unformalized Steps

Every assumption is passed explicitly via four strictly separated structures in `ModularSchanuel/Defs/Inputs.lean`:
- **`ClassicalModularTheory` (refereed classical abstract interface):** Holomorphicity (`DifferentiableAt ℂ`) and genuine complex differentiation (`deriv`) of `(E₂, E₄, E₆, j)` on `ℍ`, Ramanujan's three ODEs (Ramanujan 1916), `Δ ≠ 0`, `j` definition, non-CM avoidance of `{0, 1728}`, CM algebraicity of `j`, Lang (1987, Ch. 5) modular polynomials `Φ_s`, and Chowla--Selberg values at `i` and `e^{2πi/3}` (Nesterenko 1996).
- **`OpenAISchanuelInput` (December 2026 preprint):** *Schanuel's conjecture* (`https://github.com/openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Theorem 1.1, p. 1).
- **`OpenPaperLemma62` (open paper step — NOT an external input):** Lemma 6.2(2) monic polynomial `P_M(X; τ)` and Theorem 1.5 Step 3 `q`-expansion vanishing implication.
- **`Main1PaperEngine` (open paper step — NOT an external input):** Theorem 5.7 / Theorem 1.1 reduced-tuple transcendence-degree lower bound (including `r = 0`).

The geometric, mixed-Hodge, Mumford--Tate, 1-motive, and period-monodromy proofs of Sections 2--5 and 7 (Proposition 3.3, Lemmas 3.4--3.7, Proposition 3.8, Lemmas 4.1 & 4.4, Proposition 4.5, Theorem 4.6 constructibility transfer, Lemmas 5.1--5.5, Proposition 5.6, Theorem 5.7 geometric rank, Lemma 6.2(1)--(2), Lemmas 7.1--7.4, and Theorem 1.7 geometric split-path rank) are **not formalized** due to missing combined mixed-Hodge, Mumford--Tate, 1-motive, and period-monodromy infrastructure in Mathlib (while Mathlib `v4.35.0` includes foundational `Scheme` and étale-site definitions, the combined Hodge/period/monodromy machinery used in Sections 2--5 and 7 is absent).

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details and proof-method notes.

## 3. Release Verification

All checks ran cleanly on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with the nine pinned packages from `lake-manifest.json` against the frozen proof tree (`b81dc95202dbbab0f5ad7f7dec4e62daa02b9494`; subsequent documentation updates leave all `.lean`, `lake*`, `scripts/`, and `comparator/` files byte-identical):

- **Clean build (`./scripts/check.sh` from empty):** PASS (`3,003` Lake jobs, `90.64 s`, `2,747,660 KiB` peak RSS, clean Git status; `38` lint warnings: `32` in `Main23.lean` and `6` in `Main4Zeros.lean`).
- **Direct `#check` & `#print axioms` (`PrintAxioms.lean`):** 22/22 targets verified using only Lean's three standard foundations (`lem_4_3_rank_tally` uses `propext` and `Quot.sound`; the other 21 also use `Classical.choice`).
- **Native module replay & whole-library export:** `10` library modules inventoried (`1` declaration-free root + `9` replayed modules), `520/520` requested constants (including `226` private names) in `41,140` declaration records (`267,731,682` bytes, SHA-256 `468c58ef8c4b5cabe0b256eec60a17c6a221af3ca7e66774ec901f7a756ac18d`). All seven independent export checker runs passed:
  - `leanchecker --from-export`: accepted (`103.64 s`)
  - `leanchecker-paranoid --from-export`: accepted (`135.21 s`)
  - `lean4lean --import`: accepted, `41,137` declarations (`157.76 s`)
  - `con-leche --verified`: accepted, `41,140` declarations (`14.19 s`)
  - `con-ron --verified`: accepted, `41,140` declarations (`8.27 s`)
  - Bundled `nanoda_bin` and standalone `nanoda 0.4.32` (two runs of one checker implementation): both accepted, `43,002` declarations, zero type-checking errors (`10.91 s` and `10.33 s`; each reported one pretty-printer error `"Unable to print axioms"`, while the export inventory and direct Lean probes independently verified the standard-only foundation list).
- **Sandboxed `lake comparator` (all 22 targets, zero signature drift):**
  - Standard mode: PASS (`163.90 s`, `Your solution is okay!`)
  - `--paranoid` mode (`leanchecker-paranoid`, `lean4lean`, bundled `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker`): PASS (`484.21 s`, `Your solution is okay!`; target-specific export: `41,001` in `lean4lean`, `41,004` in each `con-*` checker).
