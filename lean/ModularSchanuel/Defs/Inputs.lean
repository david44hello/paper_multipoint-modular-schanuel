/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Explicit Hypotheses: Strictly Separated External Inputs vs Open Paper Engine

Every outside-literature result and every unformalized geometric/analytic/modular engine step
is passed explicitly as a named `structure` hypothesis (zero custom foundational declarations).
The four structures are kept strictly separate:
1. `ClassicalModularTheory`: conditional abstract interface packaging classical refereed
   identities for the normalized Eisenstein series `(E₂, E₄, E₆)`, modular invariant `j`,
   genuine complex derivatives `deriv` on the open upper half-plane `ℍ` obeying Ramanujan's
   ODEs, Lang Ch. 5 modular polynomials `Φ_s`, and Chowla--Selberg values at `i` and `e^{2πi/3}`.
2. `OpenAISchanuelInput`: UNREFEREED December 2026 preprint *Schanuel's conjecture*
   (`https://github.com/openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`,
   Theorem 1.1, p. 1; passing from `ℚ` to `Qbar` preserves transcendence degree).
3. `OpenPaperLemma62`: EXPLICIT OPEN PAPER STEP (Lemma 6.2(2) modular polynomial `P_M(X; τ)`
   for `F_M` and the `q`-expansion vanishing implication of Theorem 1.5 Step 3; separated
   from `ClassicalModularTheory` because these are proved in the paper rather than imported
   as classical black boxes).
4. `Main1PaperEngine`: EXPLICIT OPEN PAPER STEP (Theorem 5.7 / Theorem 1.1 full-rank
   transcendence bound for arbitrary reduced modular tuples and optional toric logarithms
   modulo `θℚ`, including `r = 0`; separated from external inputs because Sections 2--5
   combine the December 2026 preprints with algebraic-geometry / Hodge-theory / monodromy
   machinery absent from Mathlib).
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel

/-- Generating set `F_mod(τ) = {π, τ, E₂(τ), E₄(τ), E₆(τ)}`. -/
def modGenSet (E2 E4 E6 : ℂ → ℂ) (τ : ℂ) : Set ℂ :=
  {(Real.pi : ℂ), τ, E2 τ, E4 τ, E6 τ}

/-- Generating set for Theorem 1.1:
`{π} ∪ ⋃ᵢ {τᵢ, q(τᵢ), E₂(τᵢ), E₄(τᵢ), E₆(τᵢ)} ∪ ⋃ₖ {zₖ, exp(zₖ)}`. -/
def main1GenSet (E2 E4 E6 : ℂ → ℂ) {n s : ℕ} (τ : Fin n → ℂ) (z : Fin s → ℂ) : Set ℂ :=
  insert (Real.pi : ℂ)
    ((⋃ i : Fin n, {τ i, qNome (τ i), E2 (τ i), E4 (τ i), E6 (τ i)}) ∪
     (⋃ k : Fin s, {z k, Complex.exp (z k)}))

/-- Generating set for Theorem 5.7 (reduced modular + optional toric list, including `r = 0`
without adjoining `q(τᵢ)`): `{π} ∪ ⋃ᵢ {τᵢ, E₂(τᵢ), E₄(τᵢ), E₆(τᵢ)} ∪ ⋃ᵥ {ζᵥ, exp(ζᵥ)}`. -/
def fullRankGenSet (E2 E4 E6 : ℂ → ℂ) {n r : ℕ} (τ : Fin n → ℂ) (ζ : Fin r → ℂ) : Set ℂ :=
  insert (Real.pi : ℂ)
    ((⋃ i : Fin n, {τ i, E2 (τ i), E4 (τ i), E6 (τ i)}) ∪
     (⋃ ν : Fin r, {ζ ν, Complex.exp (ζ ν)}))

/-- The holomorphic weight-2 quasi-modular combination `F_M(τ)` of Lemma 6.2. -/
def FMVal (E2 : ℂ → ℂ) (M : Matrix (Fin 2) (Fin 2) ℚ) (τ : ℂ) : ℂ :=
  ((M.det : ℂ) * E2 (mobiusAct M τ)) / (((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)) ^ 2)
    - E2 τ - (12 * (M 1 0 : ℂ)) / (theta * ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)))

/-- Conditional abstract interface for classical refereed modular-form, Ramanujan ODE,
modular-polynomial, and Chowla--Selberg identities (Ramanujan 1916; Lang 1987 Ch. 5;
Nesterenko 1996). Derivatives `j'`, `j''`, `DJ`, `D²J` are anchored directly to genuine
complex differentiation `deriv` on the open upper half-plane `ℍ`, with zero pre-differentiated
formulas for `DJ` or `D²J`. -/
structure ClassicalModularTheory where
  E2 : ℂ → ℂ
  E4 : ℂ → ℂ
  E6 : ℂ → ℂ
  j : ℂ → ℂ
  j' : ℂ → ℂ
  j'' : ℂ → ℂ
  J : ℂ → ℂ
  DJ : ℂ → ℂ
  D2J : ℂ → ℂ
  Phi : ℕ → MvPolynomial (Fin 2) ℤ
  /-- Holomorphicity of `E₂, E₄, E₆` on `ℍ`. -/
  diff_E2 : ∀ τ, InH τ → DifferentiableAt ℂ E2 τ
  diff_E4 : ∀ τ, InH τ → DifferentiableAt ℂ E4 τ
  diff_E6 : ∀ τ, InH τ → DifferentiableAt ℂ E6 τ
  /-- Discriminant nonvanishing on `ℍ`: `E₄(τ)³ - E₆(τ)² ≠ 0`. -/
  delta_ne_zero : ∀ τ, InH τ → E4 τ ^ 3 - E6 τ ^ 2 ≠ 0
  /-- Definition `j(τ) = 1728 E₄(τ)³ / (E₄(τ)³ - E₆(τ)²)`. -/
  j_def : ∀ τ, InH τ → j τ = 1728 * E4 τ ^ 3 / (E4 τ ^ 3 - E6 τ ^ 2)
  /-- `J(q(τ)) = j(τ)` and genuine complex derivatives `j' = dj/dτ`, `j'' = d²j/dτ²`,
  `DJ = θ⁻¹ j'`, `D²J = θ⁻² j''` on `ℍ`. -/
  J_qNome : ∀ τ, InH τ → J (qNome τ) = j τ
  j'_def : ∀ τ, InH τ → j' τ = deriv j τ
  j''_def : ∀ τ, InH τ → j'' τ = deriv (deriv j) τ
  DJ_qNome : ∀ τ, InH τ → DJ (qNome τ) = deriv j τ / theta
  D2J_qNome : ∀ τ, InH τ → D2J (qNome τ) = deriv (deriv j) τ / theta ^ 2
  /-- Ramanujan's differential system on `ℍ` (Ramanujan 1916): `Df = θ⁻¹ f'`. -/
  ram_E2 : ∀ τ, InH τ → deriv E2 τ / theta = (E2 τ ^ 2 - E4 τ) / 12
  ram_E4 : ∀ τ, InH τ → deriv E4 τ / theta = (E2 τ * E4 τ - E6 τ) / 3
  ram_E6 : ∀ τ, InH τ → deriv E6 τ / theta = (E2 τ * E6 τ - E4 τ ^ 2) / 2
  /-- Non-CM points avoid `j = 0` and `j = 1728` (since `j = 0, 1728` have CM by `ℚ(√-3), ℚ(i)`). -/
  nonCM_j_ne : ∀ τ, InH τ → ¬ IsCM τ → j τ ≠ 0 ∧ j τ ≠ 1728
  /-- At every CM point `τ ∈ ℍ`, `j(τ) ∈ Qbar` (classical CM theory). -/
  cm_j_mem_Qbar : ∀ τ, IsCM τ → j τ ∈ Qbar
  /-- Classical modular polynomial `Φ_s ∈ ℤ[X, Y]` (Lang 1987, Ch. 5):
  vanishes at `(j(τ₁), j(τ₂))` for primitive `g ∈ Mat₂(ℤ)` of determinant `s ≥ 1`,
  and is irreducible over `Qbar` as a bivariate polynomial. -/
  Phi_vanish : ∀ (s : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℂ),
    0 < s → IsPrimitiveMat2 g → g.det = (s : ℤ) → InH τ₁ → InH τ₂ →
    τ₂ = mobiusActInt g τ₁ →
    MvPolynomial.aeval ![j τ₁, j τ₂] (Phi s) = 0
  Phi_irred_Qbar : ∀ s : ℕ, 0 < s →
    Irreducible (MvPolynomial.map (algebraMap ℤ Qbar) (Phi s))
  /-- Classical Chowla--Selberg values at `τ = i` and `τ = e^{2πi/3}`
  (Nesterenko 1996 / Chowla--Selberg). -/
  j_I : j Complex.I = 1728
  j_rho : j (Complex.exp (2 * Real.pi * Complex.I / 3)) = 0
  E4_I : E4 Complex.I = 3 * (Complex.Gamma (1 / 4)) ^ 8 / ((2 : ℂ) ^ 6 * (Real.pi : ℂ) ^ 6)
  E6_rho : E6 (Complex.exp (2 * Real.pi * Complex.I / 3)) =
    27 * (Complex.Gamma (1 / 3)) ^ 18 / ((2 : ℂ) ^ 9 * (Real.pi : ℂ) ^ 12)

/-- UNREFEREED December 2026 preprint input `[OAI-S]`: *Schanuel's conjecture*
(`https://github.com/openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`,
Theorem 1.1, p. 1; passing from `ℚ` to `Qbar` preserves transcendence degree). -/
structure OpenAISchanuelInput where
  exp_schanuel : ∀ {k : ℕ} (w : Fin k → ℂ),
    LinearIndependent ℚ w →
    (k : Cardinal) ≤ trdegQbar (Set.range w ∪ Set.range (fun i => Complex.exp (w i)))

/-- EXPLICIT OPEN PAPER STEP (NOT a classical external input):
Lemma 6.2(2) (monic polynomial `P_M(X; τ)` for `F_M(τ)` over `Qbar[E₄, E₆]` with zero
constant-term evaluations `e_k(0, 0) = 0`) together with the `q`-expansion vanishing step
used at the end of Theorem 1.5 Step 3 (`e_D = 0` for upper-triangular `M = [[a, b], [0, d]]`
forces `F_M ≡ 0` on `ℍ` and hence `a = d` and `d ∣ b`). -/
structure OpenPaperLemma62 (M : ClassicalModularTheory) where
  FM_monic_poly : ∀ (A : Matrix (Fin 2) (Fin 2) ℚ), 0 < A.det →
    ∃ (D : ℕ) (e : ℕ → MvPolynomial (Fin 2) Qbar),
      0 < D ∧
      (∀ k, 1 ≤ k → k ≤ D → MvPolynomial.eval ![(0 : Qbar), 0] (e k) = 0) ∧
      (∀ τ : ℂ, InH τ →
        (FMVal M.E2 A τ) ^ D +
          ∑ k ∈ Finset.Icc 1 D, (-1 : ℂ) ^ k *
            MvPolynomial.aeval (R := Qbar) ![M.E4 τ, M.E6 τ] (e k) *
            (FMVal M.E2 A τ) ^ (D - k) = 0) ∧
      (∀ (a d : ℕ) (b : ℤ), 0 < a → 0 < d →
        A = ![![(a : ℚ), (b : ℚ)], ![0, (d : ℚ)]] →
        e D = 0 →
        a = d ∧ (d : ℤ) ∣ b)

/-- EXPLICIT OPEN PAPER ENGINE STEP (NOT an external input):
Theorem 5.7 / Theorem 1.1 full-rank transcendence bound for arbitrary reduced modular tuples
and optional `ℚ`-independent toric logarithms modulo `θℚ` (including `r = 0`).
In the paper, Sections 2--5 reduce this bound to the December 2026 preprints `[OAI-M]`,
`[OAI-MT]`, `[OAI-S]` via algebraic varieties, étale covers, mixed Hodge structures,
Mumford--Tate groups, and André's normality theorem (areas absent from Mathlib). -/
structure Main1PaperEngine (M : ClassicalModularTheory) where
  full_rank_trdeg : ∀ {n r : ℕ} (τ : Fin n → ℂ) (ζ : Fin r → ℂ),
    (∀ i, InH (τ i)) →
    LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν => ζ ν / theta)) →
    ((3 * countNonCMOrbits τ + countCMFields τ + 1 + r : ℕ) : Cardinal) ≤
      trdegQbar (fullRankGenSet M.E2 M.E4 M.E6 τ ζ)

end ModularSchanuel
