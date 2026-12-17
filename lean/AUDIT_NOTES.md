# Audit Notes — Multi-Point Modular Schanuel Lean 4 Assessment

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## 1. Foundations & Zero Custom Declarations

All 22 theorems in `lean/ModularSchanuel/Paper/Statements.lean` are proved with zero `sorry`
in `lean/` (the sibling `comparator/Challenge/Statements.lean` intentionally holds 22 `sorry`
placeholders for `lake comparator`) and zero custom foundational declarations; every
declaration depends only on Lean 4's three standard foundations (`propext`, `Classical.choice`,
`Quot.sound`).

## 2. Strict Separation of External Inputs vs Open Paper Steps

Four explicit `structure` hypotheses live in `ModularSchanuel/Defs/Inputs.lean`:

1. **`ClassicalModularTheory` (REFEREED classical abstract interface):**
   Packages standard classical identities for `(E₂, E₄, E₆, j)` on the open upper half-plane
   `ℍ` (holomorphicity `DifferentiableAt ℂ`, genuine Mathlib complex differentiation `deriv`,
   Ramanujan's 3 ODEs [Ramanujan 1916], `Δ ≠ 0`, `j` definition, non-CM avoidance of `{0, 1728}`,
   CM algebraicity of `j`, Lang Ch. 5 modular polynomials `Φ_s`, and Chowla--Selberg formulas
   at `i` and `e^{2πi/3}`). Note that this is a conditional abstract interface (the `q`-series
   of `E₂, E₄, E₆` are not constructed via `tsum` in Lean); `j'` and `j''` are anchored directly
   to `deriv j` and `deriv (deriv j)`, and Lemma 6.1 genuinely differentiates `j` twice on `ℍ`.
2. **`OpenAISchanuelInput` (December 2026 preprint):**
   *Schanuel's conjecture* (`https://github.com/openai/math`, commit
   `0a7d702ba75db81ba09de7600adeefcd637588c1`, Theorem 1.1, p. 1; passing from `ℚ` to `Qbar`
   preserves transcendence degree).
3. **`OpenPaperLemma62` (OPEN PAPER STEP — NOT an external input):**
   Packages Lemma 6.2(2) (the monic polynomial `P_M(X; τ)` for `F_M(τ)` over `Qbar[E₄, E₆]`
   with `e_k(0, 0) = 0`) and the `q`-expansion vanishing step at the end of Theorem 1.5 Step 3.
   Kept strictly separate from `ClassicalModularTheory` because these are proved in the paper.
4. **`Main1PaperEngine` (OPEN PAPER STEP — NOT an external input):**
   Packages the reduced-tuple transcendence-degree lower bound of Theorem 5.7 / Theorem 1.1
   (for arbitrary `r ≥ 0` `ℚ`-independent toric logarithms modulo `θℚ`, including `r = 0`).
   In the paper, Sections 2--5 establish this bound from the three December 2026
   preprints `[OAI-M]`, `[OAI-MT]`, `[OAI-S]` using combined arithmetic-Hodge, mixed-Hodge,
   Mumford--Tate, 1-motive, and period-monodromy infrastructure not yet available in Mathlib.

## 3. Proof-Method Notes & Unformalized Geometric Steps

- **Nine algebraic and numerical implications with no extra input structures:**
  - `lem_2_1_per_eis` assumes the explicit Legendre homothety identities `(2.2)` and `j_Leg` equation as binders.
  - `lem_2_3_minkowski_mod4` proves Minkowski's mod-4 torsion-freeness for all `d`.
  - `lem_3_2_levi_splitting` proves kernel splitting (`U_H = U_ab ⊕ U_tor`) and necessary translation constraints given a lifted dilation `h₀ ∈ H` and a scalar-closed unipotent kernel (it does not prove existence of the lift `h₀` or the converse subgroup classification).
  - `lem_3_6_spurious_branch` proves the bivariate lowest-`V`-coefficient elimination algebra over any field `K`.
  - `lem_4_3_rank_tally` and `lem_4_3_hilbert_bound` prove the numerical dimension tally and binomial lower bound alone (not differential independence or smooth-germ ideal generation).
  - `thm_4_6_transfer_contradiction`, `thm_5_7_induction`, and `thm_1_7_split_induction` prove the contact-vs-Hilbert contradiction arithmetic and the abstract induction recurrences alone (not geometric rank or constructibility transfer).
- **Theorem 1.3(c) (`thm_1_3_main3_c` and `thm_1_3_main3_c_rat`):** Both the `Qbar`-irreducible
  claim and the standalone `ℚ`-irreducible claim (Waldschmidt Conj. 3.25, without assuming
  irreducibility over `Qbar`) are proved genuinely via UFD Gauss's lemma / Bézout proportionality
  in `(Qbar[X])[Y]` (avoiding resultant boilerplate) and rational descent.
- **Remark 6.4 (`rem_6_4_sebbar`):** Part 1 assumes compatible Legendre scaling data `(lam, κ)`
  for the lattice (rather than constructing `(lam, κ)` from an arbitrary lattice).
- **Unformalized geometric/Hodge/monodromy steps:** Proposition 3.3, Lemmas 3.4--3.7 (geometric
  V\'elu height tower), Proposition 3.8, Lemma 4.1, Lemma 4.4, Proposition 4.5, Theorem 4.6
  (constructibility transfer), Lemmas 5.1--5.5, Proposition 5.6, Theorem 5.7 (geometric rank),
  Lemma 6.2(1)--(2), Lemmas 7.1--7.4, and Theorem 1.7 (geometric split-path rank) remain
  unformalized due to missing combined mixed-Hodge, Mumford--Tate, 1-motive, and
  period-monodromy infrastructure in Mathlib (while Mathlib `v4.35.0` includes foundational
  `Scheme` and étale-site definitions, it lacks the combined Hodge/period/monodromy machinery
  used in Sections 2--5 and 7).
