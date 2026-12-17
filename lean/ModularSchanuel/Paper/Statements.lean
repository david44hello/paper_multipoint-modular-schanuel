/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import ModularSchanuel.Defs.Inputs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import ModularSchanuel.Proofs.CoreAlgebra
import ModularSchanuel.Proofs.RamanujanFM
import ModularSchanuel.Proofs.BertrandAlgebra
import ModularSchanuel.Proofs.Main23
import ModularSchanuel.Proofs.Main4Zeros

/-!
# Paper Statements for Multi-Point Modular Schanuel and Bertrand's Conjectures

Formal statements matching the paper's exact numbering:
- **Unconditional algebraic and combinatorial cores (Sections 2--5, 7):**
  `lem_2_1_per_eis`, `lem_2_3_minkowski_mod4`, `lem_3_2_levi_splitting`,
  `lem_3_6_spurious_branch`, `lem_4_3_rank_tally`, `lem_4_3_hilbert_bound`,
  `thm_4_6_transfer_contradiction`, `thm_5_7_induction`, `thm_1_7_split_induction`.
- **Headline theorems and corollaries (Sections 1 and 6), conditional on the strictly
  separated structures `ClassicalModularTheory` (refereed classical abstract interface),
  `OpenAISchanuelInput` (unrefereed Dec 2026 preprint `[OAI-S]` Thm. 1.1),
  `OpenPaperLemma62` (open paper step Lemma 6.2(2) + Thm. 1.5 Step 3 `q`-expansion), and
  `Main1PaperEngine` (open paper engine step Theorem 5.7 / Theorem 1.1):**
  `lem_6_1_ramanujan`, `lem_6_2_FM_CM`, `thm_1_1_main1`, `thm_1_2_main2_MSCD`,
  `thm_1_2_main2_MSC`, `thm_1_3_main3_a`, `thm_1_3_main3_b`, `thm_1_3_main3_c`,
  `thm_1_3_main3_c_rat`, `cor_1_4_five_constants`, `thm_1_5_main4`,
  `cor_1_6_e2_zeros`, `rem_6_4_sebbar`.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Paper

open scoped Classical
open ModularSchanuel

/-! ## Part I: Unconditional Core Algebraic and Combinatorial Lemmas (Sections 2--5, 7) -/

/-- **Lemma 2.1** (Universal period--Eisenstein field equivalence):
Given `τ ∈ ℍ`, `λ ∈ ℂ \ {0, 1}`, Eisenstein values `(E₂, E₄, E₆)` with `E₄³ - E₆² ≠ 0`,
Legendre model `j_Leg(λ) = 1728 E₄³ / (E₄³ - E₆²)`, and oriented periods `(ω₁, ω₂, η₁, η₂)`
satisfying `ω₁ ≠ 0`, `ω₂ / ω₁ = τ`, Legendre's relation `ω₂ η₁ - ω₁ η₂ = θ`, and the
homothety identities (2.2), the subfields `F_mod(τ) = Qbar(π, τ, E₂, E₄, E₆)` and
`F_per(λ) = Qbar(λ, ω₁, ω₂, η₁, η₂, θ)` have the exact same algebraic closure in `ℂ`
and identical transcendence degree over `Qbar`. -/
theorem lem_2_1_per_eis
    (τ lam E2v E4v E6v ω₁ ω₂ η₁ η₂ : ℂ)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hΔ : E4v ^ 3 - E6v ^ 2 ≠ 0)
    (hj : jLeg lam = 1728 * E4v ^ 3 / (E4v ^ 3 - E6v ^ 2))
    (hω₁ : ω₁ ≠ 0) (hτ : ω₂ / ω₁ = τ)
    (hLeg : ω₂ * η₁ - ω₁ * η₂ = theta)
    (hg2 : g2Leg lam = theta ^ 4 / (12 * ω₁ ^ 4) * E4v)
    (hg3 : g3Leg lam = -(theta ^ 6 / (216 * ω₁ ^ 6)) * E6v)
    (hη1 : η₁ = -(theta ^ 2 / (12 * ω₁)) * E2v)
    (hη2 : η₂ = τ * η₁ - theta / ω₁) :
    SameAlgClosureQbar {(Real.pi : ℂ), τ, E2v, E4v, E6v} {lam, ω₁, ω₂, η₁, η₂, theta} ∧
    trdegQbar {(Real.pi : ℂ), τ, E2v, E4v, E6v} = trdegQbar {lam, ω₁, ω₂, η₁, η₂, theta} :=
  Proofs.lem_2_1_per_eis_proved τ lam E2v E4v E6v ω₁ ω₂ η₁ η₂ hlam0 hlam1 hΔ hj hω₁ hτ hLeg
    hg2 hg3 hη1 hη2

/-- **Lemma 2.3 (Minkowski mod-4 torsion-freeness core):**
For every `d ≥ 1`, the principal congruence kernel `K_d(4) = ker(GL_d(ℤ) → GL_d(ℤ/4ℤ))`
is torsion-free: if `M ∈ Mat_{d×d}(ℤ)` satisfies `M ≡ I_d (mod 4)` and `M^n = I_d` for some
`n ≥ 1`, then `M = I_d`. -/
theorem lem_2_3_minkowski_mod4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (h4 : ∀ i j, (4 : ℤ) ∣ (M - 1) i j)
    (n : ℕ) (hn : 0 < n) (hMn : M ^ n = 1) :
    M = 1 :=
  Proofs.lem_2_3_minkowski_mod4_proved M h4 n hn hMn

/-- **Lemma 3.2 (Weight-2/4 Levi splitting):**
Over any characteristic-zero field `F`, let `H ⊆ M_amb(F)` be a subgroup of the semidirect
product `G_amb(F) ⋉ (V_ab ⊕ F^r)` containing an element `h₀ = (2I₂, ..., 2I₂, 4, v₀, w₀)`
above the central weight dilation `c₀ = (2I₂, ..., 2I₂, 4)`, and let `U_H` be its unipotent
kernel `{(I, 1, u_ab, u_tor) ∈ H}` closed under `F`-scalar multiplication (a vector subgroup).
Then:
1. `U_H` splits as `U_ab ⊕ U_tor` (each coordinate projection lies back in `U_H`), and
2. Setting `r_ab := v₀` and `r_tor := (1/3) • w₀`, every `h = (a, t, b_ab, b_tor) ∈ H`
   satisfies `b_ab - (a_ab - I) r_ab ∈ U_ab` and `b_tor - (t - 1) r_tor ∈ U_tor`. -/
theorem lem_3_2_levi_splitting
    {F : Type*} [Field F] [CharZero F] {N bTot r : ℕ}
    (slot : Fin bTot → Fin N)
    (H : Set (AmbElem F N bTot r))
    (hMul : ∀ x ∈ H, ∀ y ∈ H, ambMul slot x y ∈ H)
    (hInv : ∀ x ∈ H, ambInv slot x ∈ H)
    (hInvA : ∀ x ∈ H, ∀ i : Fin N, IsUnit (x.a i))
    (hInvT : ∀ x ∈ H, x.t ≠ 0)
    (hUScale : ∀ (c : F) (uAb : Fin bTot → Fin 2 → F) (uTor : Fin r → F),
      (⟨fun _ => 1, 1, uAb, uTor⟩ : AmbElem F N bTot r) ∈ H →
      (⟨fun _ => 1, 1, fun k => c • uAb k, fun ν => c * uTor ν⟩ : AmbElem F N bTot r) ∈ H)
    (v₀ : Fin bTot → Fin 2 → F) (w₀ : Fin r → F)
    (hh₀ : ambWeightDilation v₀ w₀ ∈ H) :
    (∀ (uAb : Fin bTot → Fin 2 → F) (uTor : Fin r → F),
      (⟨fun _ => 1, 1, uAb, uTor⟩ : AmbElem F N bTot r) ∈ H →
      (⟨fun _ => 1, 1, uAb, 0⟩ : AmbElem F N bTot r) ∈ H ∧
      (⟨fun _ => 1, 1, 0, uTor⟩ : AmbElem F N bTot r) ∈ H) ∧
    (∀ h ∈ H,
      (⟨fun _ => 1, 1,
        fun k => h.bAb k - Matrix.mulVec (h.a (slot k) - 1) (v₀ k),
        0⟩ : AmbElem F N bTot r) ∈ H ∧
      (⟨fun _ => 1, 1,
        0,
        fun ν => h.bTor ν - (h.t - 1) * ((3 : F)⁻¹ * w₀ ν)⟩ : AmbElem F N bTot r) ∈ H) :=
  Proofs.lem_3_2_levi_splitting_proved slot H hMul hInv hInvA hInvT hUScale v₀ w₀ hh₀

/-- **Lemma 3.6 (Spurious-branch cancellation algebra):**
Over a field `K`, given finitely many branches `ξ : Fin m` with multiplicities `e ξ ≥ 1`
and pairs `(B ξ, C ξ) ∈ K × K`, consider the bivariate polynomial
`F(V, U) = ∏_ξ (V + U * C ξ - B ξ)^{e ξ} ∈ (K[U])[V]`.
Let `k_min := ∑_{ξ : C ξ = 0 ∧ B ξ = 0} e ξ` be the exact multiplicity of the zero-branch
factor `V`. Then the coefficient of `V^{k_min}` in `F` is a nonzero polynomial `Q(U) ∈ K[U]`
whenever at least one branch has `C ξ₀ ≠ 0`, and for every branch `ξ₀` with `C ξ₀ ≠ 0`,
`Q(B ξ₀ / C ξ₀) = 0`. -/
theorem lem_3_6_spurious_branch
    {K : Type*} [Field K] {m : ℕ}
    (B C : Fin m → K) (e : Fin m → ℕ) (he : ∀ ξ, 0 < e ξ)
    (ξ₀ : Fin m) (hC₀ : C ξ₀ ≠ 0) :
    let F : Polynomial (Polynomial K) :=
      ∏ ξ : Fin m, (Polynomial.X + Polynomial.C (Polynomial.C (C ξ) * Polynomial.X - Polynomial.C (B ξ))) ^ e ξ
    let kMin : ℕ := ∑ ξ ∈ Finset.univ.filter (fun ξ => C ξ = 0 ∧ B ξ = 0), e ξ
    F.coeff kMin ≠ 0 ∧
    (∀ k < kMin, F.coeff k = 0) ∧
    Polynomial.eval (B ξ₀ / C ξ₀) (F.coeff kMin) = 0 :=
  Proofs.lem_3_6_spurious_branch_proved B C e he ξ₀ hC₀

/-- **Lemma 4.3 (Part 2 — Exact tangent-rank count for admissible subgroups):**
For any admissible subgroup `H` of dimension `h = 3m' + c' + 1 + u_ab + u_tor` inside the
ambient affine space of dimension `dim M = 4 N_ell + 1 + 2 b_tot + r` (with `m' + c' ≤ N_ell`,
`u_ab ≤ 2 b_tot`, `u_tor ≤ r`), the rank of the defining degree-`≤ 2` differentials
(cluster intertwiners, CM centralizers, determinants, and translations) equals `dim M - h`. -/
theorem lem_4_3_rank_tally
    (N_ell m' c' b_tot r u_ab u_tor : ℕ)
    (hmc : m' + c' ≤ N_ell) (hab : u_ab ≤ 2 * b_tot) (htor : u_tor ≤ r) :
    4 * (N_ell - m' - c') + 2 * c' + (m' + c') + (2 * b_tot - u_ab) + (r - u_tor) +
      (3 * m' + c' + 1 + u_ab + u_tor) =
    4 * N_ell + 1 + 2 * b_tot + r :=
  Proofs.lem_4_3_rank_tally_proved N_ell m' c' b_tot r u_ab u_tor hmc hab htor

/-- **Lemma 4.3 (Part 3 — Uniform Hilbert polynomial lower bound):**
For every `d ≥ 1`, `h ≤ d_amb`, we have `C(d + h, h) ≥ d^h / h! ≥ (d_amb!)^{-1} · d^h`. -/
theorem lem_4_3_hilbert_bound (d h d_amb : ℕ) (hh : h ≤ d_amb) :
    (d : ℝ) ^ h / (Nat.factorial d_amb : ℝ) ≤ (d : ℝ) ^ h / (Nat.factorial h : ℝ) ∧
    (d : ℝ) ^ h / (Nat.factorial h : ℝ) ≤ (Nat.choose (d + h) h : ℝ) :=
  Proofs.lem_4_3_hilbert_bound_proved d h d_amb hh

/-- **Theorem 4.6 (Contact-vs-Hilbert jet contradiction arithmetic):**
For any `η₀ > 0`, `C₀ > 0`, `C₁ ≥ 0`, and `d_amb ≥ 1`, there exist integers `L₀ ≥ 1` and
`d ≥ 2` such that for `n₀ = L₀ * d`, every `1 ≤ h ≤ d_amb`, and any `q_k ≥ C₀ · d^h` and
`hF ≥ n₀ · q_k - C₁ · ∑_{j=1}^{n₀} j^{h-1}`, we have `hF / q_k > ((3 - η₀) / η₀) · d`. -/
theorem thm_4_6_transfer_contradiction
    (η₀ C₀ C₁ : ℝ) (hη : 0 < η₀) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (d_amb : ℕ) :
    ∃ (L₀ d : ℕ), 1 ≤ L₀ ∧ 2 ≤ d ∧
      ∀ (h : ℕ), 1 ≤ h → h ≤ d_amb →
      ∀ (q_k hF : ℝ), C₀ * (d : ℝ) ^ h ≤ q_k →
        ((L₀ * d : ℕ) : ℝ) * q_k - C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) ≤ hF →
        ((3 - η₀) / η₀) * (d : ℝ) < hF / q_k :=
  Proofs.thm_4_6_transfer_contradiction_proved η₀ C₀ C₁ hη hC₀ hC₁ d_amb

/-- **Theorem 5.7 (Abstract multi-factor dimension-peeling recurrence):**
Abstract arithmetic induction recurrence underlying Theorem 5.7 (does not formalize the
geometric rank construction itself): if a rank functional `rank(m, c, r)` satisfies the
algebraic-moduli base case `3m + c + 1 + r` and peels `k ≥ 1` varying non-CM blocks with
`rank(m) = 3k + rank(m - k)`, then `rank(m, c, r) = 3m + c + 1 + r` for all `m, c, r`. -/
theorem thm_5_7_induction
    {α : Type*} (isAlgMod : α → Prop)
    (c r : ℕ)
    (rank : ∀ {m : ℕ}, (Fin m → α) → ℕ)
    (hBase : ∀ {m : ℕ} (lams : Fin m → α), (∀ i, isAlgMod (lams i)) →
      rank lams = 3 * m + c + 1 + r)
    (hPeel : ∀ {m : ℕ} (lams : Fin m → α), (∃ i, ¬ isAlgMod (lams i)) →
      ∃ (k : ℕ) (m' : ℕ) (lams' : Fin m' → α),
        1 ≤ k ∧ m' + k = m ∧ rank lams = 3 * k + rank lams')
    {m : ℕ} (lams : Fin m → α) :
    rank lams = 3 * m + c + 1 + r :=
  Proofs.thm_5_7_induction_proved isAlgMod c r rank hBase hPeel lams

/-- **Theorem 1.7 (Abstract split elliptic-path induction recurrence — Steps 1 and 2):**
Abstract arithmetic induction recurrence underlying Theorem 1.7 (does not formalize the
geometric split-path rank construction itself): combining the fixed-moduli induction on
`b_tot + r` (Step 1) with varying-moduli peeling of `3k + 2 b_var` (Step 2) gives
`rank = 3m + c + 1 + 2 b_tot + r` for all configurations. -/
theorem thm_1_7_split_induction
    {α : Type*} (isAlgMod : α → Prop)
    (c : ℕ)
    (rank : ∀ {m : ℕ}, (Fin m → α) → ℕ → ℕ → ℕ)
    (hFixedBase : ∀ {m : ℕ} (lams : Fin m → α) (bTot r : ℕ),
      (∀ i, isAlgMod (lams i)) →
      (∀ (b' r' : ℕ), b' + r' < bTot + r → rank lams b' r' = 3 * m + c + 1 + 2 * b' + r') →
      rank lams bTot r = 3 * m + c + 1 + 2 * bTot + r)
    (hVarPeel : ∀ {m : ℕ} (lams : Fin m → α) (bTot r : ℕ),
      (∃ i, ¬ isAlgMod (lams i)) →
      ∃ (k m' bVar bRem : ℕ) (lams' : Fin m' → α),
        1 ≤ k ∧ m' + k = m ∧ bRem + bVar = bTot ∧
        rank lams bTot r = 3 * k + 2 * bVar + rank lams' bRem r)
    {m : ℕ} (lams : Fin m → α) (bTot r : ℕ) :
    rank lams bTot r = 3 * m + c + 1 + 2 * bTot + r :=
  Proofs.thm_1_7_split_induction_proved isAlgMod c rank hFixedBase hVarPeel lams bTot r

/-! ## Part II: Headline Theorems and Corollaries (Sections 1 and 6) -/

/-- **Lemma 6.1 (Exact Ramanujan derivative conversion):**
Whenever `τ ∈ ℍ` has `j(τ) ∉ {0, 1728}`, setting `μ_j := -j'(τ)/j(τ)` and
`ν_j := -DJ(q(τ))/J(q(τ))`, we have `μ_j = θ E₆(τ) / E₄(τ) ≠ 0`, `ν_j = E₆(τ) / E₄(τ) ≠ 0`,
the exact recovery identities for `θ² E₄(τ), θ³ E₆(τ), θ E₂(τ)` (and `E₄, E₆, E₂`), and
exact rational field equalities
`ℚ(j(τ), j'(τ), j''(τ)) = ℚ(θ E₂(τ), θ² E₄(τ), θ³ E₆(τ))` and
`ℚ(J(q(τ)), DJ(q(τ)), D²J(q(τ))) = ℚ(E₂(τ), E₄(τ), E₆(τ))`. -/
theorem lem_6_1_ramanujan (M : ClassicalModularTheory) (τ : ℂ)
    (hH : InH τ) (hj0 : M.j τ ≠ 0) (hj1728 : M.j τ ≠ 1728) :
    let μj := -M.j' τ / M.j τ
    let νj := -M.DJ (qNome τ) / M.J (qNome τ)
    μj = theta * M.E6 τ / M.E4 τ ∧ μj ≠ 0 ∧
    νj = M.E6 τ / M.E4 τ ∧ νj ≠ 0 ∧
    theta ^ 2 * M.E4 τ = μj ^ 2 * M.j τ / (M.j τ - 1728) ∧
    theta ^ 3 * M.E6 τ = μj * (theta ^ 2 * M.E4 τ) ∧
    theta * M.E2 τ = 6 * M.j'' τ / M.j' τ + 3 * (theta ^ 2 * M.E4 τ) / μj + 4 * μj ∧
    M.E4 τ = νj ^ 2 * M.J (qNome τ) / (M.J (qNome τ) - 1728) ∧
    M.E6 τ = νj * M.E4 τ ∧
    M.E2 τ = 6 * M.D2J (qNome τ) / M.DJ (qNome τ) + 3 * M.E4 τ / νj + 4 * νj ∧
    IntermediateField.adjoin ℚ {M.j τ, M.j' τ, M.j'' τ} =
      IntermediateField.adjoin ℚ {theta * M.E2 τ, theta ^ 2 * M.E4 τ, theta ^ 3 * M.E6 τ} ∧
    IntermediateField.adjoin ℚ {M.J (qNome τ), M.DJ (qNome τ), M.D2J (qNome τ)} =
      IntermediateField.adjoin ℚ {M.E2 τ, M.E4 τ, M.E6 τ} :=
  Proofs.lem_6_1_ramanujan_proof M τ hH hj0 hj1728

/-- **Lemma 6.2 (Part 3 — CM `E₂`-algebraicity):**
At any CM point `τ ∈ ℍ`, `trdeg_{Qbar} Qbar(E₄(τ), E₆(τ)) ≤ 1` and
`E₂(τ)` is algebraic over `Qbar(π, E₄(τ), E₆(τ))`.
Conditional on `ClassicalModularTheory` and the explicit open paper step `OpenPaperLemma62`. -/
theorem lem_6_2_FM_CM (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (τ : ℂ) (hCM : IsCM τ) :
    trdegQbar {M.E4 τ, M.E6 τ} ≤ 1 ∧
    IsAlgOverQbar {(Real.pi : ℂ), M.E4 τ, M.E6 τ} (M.E2 τ) :=
  Proofs.lem_6_2_FM_CM_proof M L62 τ hCM

/-- **Theorem 1.1 (Joint multi-point modular--exponential Schanuel):**
Given `τ₁,...,τₙ ∈ ℍ` spanning `m` distinct non-CM `GL₂⁺(ℚ)`-orbits and `c` distinct CM
fields, and `z₁,...,zₛ ∈ ℂ` with toric `ℚ`-rank `r`,
`trdeg_{Qbar} Qbar(π, {τᵢ, qᵢ, E₂(τᵢ), E₄(τᵢ), E₆(τᵢ)}, {zₖ, e^{zₖ}}) ≥ 3m + c + 1 + r`.
Proved from the open paper engine `Main1PaperEngine` by extracting a `ℚ`-basis of the
toric span modulo `θℚ`. -/
theorem thm_1_1_main1 (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n s : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) (z : Fin s → ℂ) :
    ((3 * countNonCMOrbits τ + countCMFields τ + 1 + toricRank τ z : ℕ) : Cardinal) ≤
      trdegQbar (main1GenSet M.E2 M.E4 M.E6 τ z) :=
  Proofs.thm_1_1_main1_proved M E τ hτ z

/-- **Theorem 1.2(a) (Full multi-point Modular Schanuel with derivatives — MSCD):**
For any `τ₁,...,τₙ ∈ ℍ` spanning `m` distinct non-CM orbits and `c*` distinct CM fields
represented among those `τₖ` with `j(τₖ) ∉ {0, 1728}`, both derivative conventions satisfy
`trdeg_{Qbar} Qbar(τ₁,...,τₙ, {j(τₖ), j'(τₖ), j''(τₖ)}) ≥ 3m + c* ≥ 3m` and
`trdeg_{Qbar} Qbar(τ₁,...,τₙ, {J(qₖ), DJ(qₖ), D²J(qₖ)}) ≥ 3m + c* ≥ 3m`. -/
theorem thm_1_2_main2_MSCD (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) :
    ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n, {τ i, M.j (τ i), M.j' (τ i), M.j'' (τ i)}) ∧
    ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n,
        {τ i, M.J (qNome (τ i)), M.DJ (qNome (τ i)), M.D2J (qNome (τ i))}) :=
  Proofs.thm_1_2_main2_MSCD_proof M E τ hτ

/-- **Theorem 1.2(b) (Full multi-point Modular Schanuel without derivatives — MSC):**
Dropping the derivatives yields `trdeg_{Qbar} Qbar(τ₁,...,τₙ, j(τ₁),...,j(τₙ)) ≥ m`. -/
theorem thm_1_2_main2_MSC (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) :
    ((countNonCMOrbits τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n, {τ i, M.j (τ i)}) :=
  Proofs.thm_1_2_main2_MSC_proof M E τ hτ

/-- **Theorem 1.3(a) (Mixed non-CM and CM algebraic arguments — Multi-point Modular LW):**
For `m` algebraic non-CM orbit representatives `τ_a ∈ ℍ ∩ Qbar` and `c` algebraic CM field
representatives `τ'_b ∈ ℍ ∩ Qbar`, with `τ̃ : Fin r → ℂ` a `ℚ`-basis modulo `ℚ` of
`span_ℚ(1, τ₁,...,τ_m, τ'_1,...,τ'_c)` and `ℰ_b := E₄(τ'_b)` if `j(τ'_b) ≠ 0` else `E₆(τ'_b)`:
the `3m + c + 1 + r` numbers `π`, `e^{2πi τ̃_ν}`, `{E₂(τ_a), E₄(τ_a), E₆(τ_a)}`, `ℰ_b`
are algebraically independent over `Qbar`, and `{j(τ_a), j'(τ_a), j''(τ_a)}` (`3m` numbers)
are algebraically independent over `Qbar`. -/
theorem thm_1_3_main3_a (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M)
    {m c r : ℕ}
    (τ : Fin m → ℂ) (τ' : Fin c → ℂ) (τTilde : Fin r → ℂ)
    (hτH : ∀ a, InH (τ a)) (hτAlg : ∀ a, τ a ∈ Qbar)
    (hτNonCM : ∀ a, ¬ IsCM (τ a))
    (hτNonIso : ∀ a b, a ≠ b → ¬ IsIsogenous (τ a) (τ b))
    (hτ'CM : ∀ b, IsCM (τ' b)) (hτ'Alg : ∀ b, τ' b ∈ Qbar)
    (hτ'Dist : ∀ b₁ b₂, b₁ ≠ b₂ →
      IntermediateField.adjoin ℚ {τ' b₁} ≠ IntermediateField.adjoin ℚ {τ' b₂})
    (hBasisIndep : LinearIndependent ℚ (Fin.cons (1 : ℂ) τTilde))
    (hBasisSpan : ∀ x ∈ Set.range τ ∪ Set.range τ',
      x ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τTilde)))
    (hBasisSub : Set.range τTilde ⊆ Set.range τ ∪ Set.range τ') :
    let Ecm : Fin c → ℂ := fun b => if M.j (τ' b) ≠ 0 then M.E4 (τ' b) else M.E6 (τ' b)
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (Sum.elim (fun ν : Fin r => qNome (τTilde ν))
        (Sum.elim (fun p : Fin m × Fin 3 =>
            match p.2 with
            | ⟨0, _⟩ => M.E2 (τ p.1)
            | ⟨1, _⟩ => M.E4 (τ p.1)
            | ⟨2, _⟩ => M.E6 (τ p.1))
          Ecm))) ∧
    AlgIndepQbar (fun p : Fin m × Fin 3 =>
      match p.2 with
      | ⟨0, _⟩ => M.j (τ p.1)
      | ⟨1, _⟩ => M.j' (τ p.1)
      | ⟨2, _⟩ => M.j'' (τ p.1)) :=
  Proofs.thm_1_3_main3_a_proof M L62 E τ τ' τTilde hτH hτAlg hτNonCM hτNonIso hτ'CM hτ'Alg
    hτ'Dist hBasisIndep hBasisSpan hBasisSub

/-- **Theorem 1.3(b) (Bertrand's Conjecture 3.24):**
Let `q₁,...,q_m ∈ Qbar` with `0 < ‖qᵢ‖ < 1` be pairwise multiplicatively independent,
let `q ∘ idx` (`idx : Fin r → Fin m`) be a maximal multiplicatively independent subtuple
(so `r = rk_ℤ ⟨q₁,...,q_m⟩ ≤ m`), and let `logq : Fin m → ℂ` be arbitrary logarithm branches
(`exp(logq i) = q i`). Then the `3m + 1 + r` numbers
`π, logq(idx 1),...,logq(idx r), {E₂(τᵢ), E₄(τᵢ), E₆(τᵢ)}` (with `τᵢ = logq i / θ`)
are algebraically independent over `Qbar`, and equivalently
`π, logq(idx 1),...,logq(idx r), {J(qᵢ), DJ(qᵢ), D²J(qᵢ)}`
are algebraically independent over `Qbar`. -/
theorem thm_1_3_main3_b (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
    (E : Main1PaperEngine M)
    {m r : ℕ} (q : Fin m → ℂ) (logq : Fin m → ℂ) (idx : Fin r → Fin m)
    (hqAlg : ∀ i, q i ∈ Qbar)
    (hqPos : ∀ i, 0 < ‖q i‖) (hqLt : ∀ i, ‖q i‖ < 1)
    (hPairIndep : ∀ i j, i ≠ j → MultIndepPair (q i) (q j))
    (hMax : IsMaxMultIndepSubtuple q idx)
    (hLog : ∀ i, Complex.exp (logq i) = q i) :
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (Sum.elim (fun k : Fin r => logq (idx k))
        (fun p : Fin m × Fin 3 =>
          match p.2 with
          | ⟨0, _⟩ => M.E2 (logq p.1 / theta)
          | ⟨1, _⟩ => M.E4 (logq p.1 / theta)
          | ⟨2, _⟩ => M.E6 (logq p.1 / theta)))) ∧
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (Sum.elim (fun k : Fin r => logq (idx k))
        (fun p : Fin m × Fin 3 =>
          match p.2 with
          | ⟨0, _⟩ => M.J (q p.1)
          | ⟨1, _⟩ => M.DJ (q p.1)
          | ⟨2, _⟩ => M.D2J (q p.1)))) :=
  Proofs.thm_1_3_main3_b_proof M S E q logq idx hqAlg hqPos hqLt hPairIndep hMax hLog

/-- **Theorem 1.3(c) (Bertrand's Conjecture 3.25 over `Qbar`, with exact primitive level):**
For `q₁, q₂ ∈ Qbar` with `0 < ‖q₁‖, ‖q₂‖ < 1` and irreducible `P ∈ Qbar[X, Y]` with
`P(J(q₁), J(q₂)) = 0`, `q₁` and `q₂` are multiplicatively dependent: there exist unique
coprime positive integers `a, b > 0` such that `ξ := q₁^a / q₂^b` is a root of unity of
exact order `e ≥ 1`, and `P = κ · Φ_{e² a b}` for some `κ ∈ Qbarˣ`. -/
theorem thm_1_3_main3_c (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
    (E : Main1PaperEngine M)
    (q₁ q₂ : ℂ) (hq₁Alg : q₁ ∈ Qbar) (hq₂Alg : q₂ ∈ Qbar)
    (hq₁Pos : 0 < ‖q₁‖) (hq₁Lt : ‖q₁‖ < 1)
    (hq₂Pos : 0 < ‖q₂‖) (hq₂Lt : ‖q₂‖ < 1)
    (P : MvPolynomial (Fin 2) Qbar) (hPirr : Irreducible P)
    (hPzero : MvPolynomial.aeval (R := Qbar) ![M.J q₁, M.J q₂] P = 0) :
    ∃ (a b e : ℕ), 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ 0 < e ∧
      (∀ a' b' : ℕ, 0 < a' → 0 < b' → Nat.Coprime a' b' →
        (∃ n : ℕ, 0 < n ∧ (q₁ ^ a' / q₂ ^ b') ^ n = 1) → a' = a ∧ b' = b) ∧
      (q₁ ^ a / q₂ ^ b) ^ e = 1 ∧
      (∀ d : ℕ, 0 < d → (q₁ ^ a / q₂ ^ b) ^ d = 1 → e ∣ d) ∧
      (∃ κ : Qbar, κ ≠ 0 ∧
        P = MvPolynomial.C κ * MvPolynomial.map (algebraMap ℤ Qbar) (M.Phi (e ^ 2 * a * b))) :=
  Proofs.thm_1_3_main3_c_proof M S E q₁ q₂ hq₁Alg hq₂Alg hq₁Pos hq₁Lt hq₂Pos hq₂Lt P hPirr hPzero

/-- **Theorem 1.3(c) (`ℚ`-irreducible form — Waldschmidt Conjecture 3.25):**
Assuming ONLY irreducibility of `Pq ∈ ℚ[X, Y]` over `ℚ` (NOT over `Qbar`) with
`Pq(J(q₁), J(q₂)) = 0`, there exist unique coprime `a, b > 0` with `ξ = q₁^a / q₂^b`
of exact order `e ≥ 1`, and `Pq = κq · Φ_{e² a b}` for some `κq ∈ ℚˣ`. -/
theorem thm_1_3_main3_c_rat (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
    (E : Main1PaperEngine M)
    (q₁ q₂ : ℂ) (hq₁Alg : q₁ ∈ Qbar) (hq₂Alg : q₂ ∈ Qbar)
    (hq₁Pos : 0 < ‖q₁‖) (hq₁Lt : ‖q₁‖ < 1)
    (hq₂Pos : 0 < ‖q₂‖) (hq₂Lt : ‖q₂‖ < 1)
    (Pq : MvPolynomial (Fin 2) ℚ) (hPqirr : Irreducible Pq)
    (hPqzero : MvPolynomial.aeval (R := ℚ) ![M.J q₁, M.J q₂] Pq = 0) :
    ∃ (a b e : ℕ), 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ 0 < e ∧
      (∀ a' b' : ℕ, 0 < a' → 0 < b' → Nat.Coprime a' b' →
        (∃ n : ℕ, 0 < n ∧ (q₁ ^ a' / q₂ ^ b') ^ n = 1) → a' = a ∧ b' = b) ∧
      (q₁ ^ a / q₂ ^ b) ^ e = 1 ∧
      (∀ d : ℕ, 0 < d → (q₁ ^ a / q₂ ^ b) ^ d = 1 → e ∣ d) ∧
      (∃ κq : ℚ, κq ≠ 0 ∧
        Pq = MvPolynomial.C κq * MvPolynomial.map (algebraMap ℤ ℚ) (M.Phi (e ^ 2 * a * b))) :=
  Proofs.thm_1_3_main3_c_rat_proof M S E q₁ q₂ hq₁Alg hq₂Alg hq₁Pos hq₁Lt hq₂Pos hq₂Lt Pq hPqirr hPqzero

/-- **Corollary 1.4 (Five classical constants simultaneously independent):**
The five numbers `π, e^π, e^{π√3}, Γ(1/4), Γ(1/3)` are algebraically independent over `Qbar`. -/
theorem cor_1_4_five_constants (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M) :
    AlgIndepQbar ![(Real.pi : ℂ), Complex.exp Real.pi, Complex.exp (Real.pi * Real.sqrt 3),
      Complex.Gamma (1 / 4), Complex.Gamma (1 / 3)] :=
  Proofs.cor_1_4_five_constants_proof M L62 E

/-- **Theorem 1.5 (Pointwise algebraic-`E₂` independence):**
Let `τ₁,...,τ_m ∈ ℍ` (`m ≥ 1`) be pairwise distinct modulo `ℤ` such that
`E₂(τᵢ)` is algebraic over `Qbar(τᵢ, q(τᵢ))` for all `i`. Then `τ₁,...,τ_m` are
automatically non-CM, pairwise non-isogenous, `ℚ`-linearly independent modulo `ℚ`, and
all `4m + 1` numbers `π, τ₁,...,τ_m, q(τ₁),...,q(τ_m), E₄(τ₁), E₆(τ₁),...,E₄(τ_m), E₆(τ_m)`
are algebraically independent over `Qbar`. -/
theorem thm_1_5_main4 (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M)
    {m : ℕ} (hm : 0 < m) (τ : Fin m → ℂ)
    (hτH : ∀ i, InH (τ i))
    (hModZ : ∀ i j, i ≠ j → ∀ k : ℤ, τ i - τ j ≠ (k : ℂ))
    (hE2Alg : ∀ i, IsAlgOverQbar {τ i, qNome (τ i)} (M.E2 (τ i))) :
    (∀ i, ¬ IsCM (τ i)) ∧
    (∀ i j, i ≠ j → ¬ IsIsogenous (τ i) (τ j)) ∧
    LinearIndependent ℚ (Fin.cons (1 : ℂ) τ) ∧
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (fun p : Fin m × Fin 4 =>
        match p.2 with
        | ⟨0, _⟩ => τ p.1
        | ⟨1, _⟩ => qNome (τ p.1)
        | ⟨2, _⟩ => M.E4 (τ p.1)
        | ⟨3, _⟩ => M.E6 (τ p.1))) :=
  Proofs.thm_1_5_main4_proof M L62 E hm τ hτH hModZ hE2Alg

/-- **Corollary 1.6 (Simultaneous independence at zeros of `E₂` distinct modulo `ℤ`):**
For any `m ≥ 1` zeros `ρ₁,...,ρ_m ∈ ℍ` of `E₂` pairwise distinct modulo `ℤ`, both `4m + 1`
tuples `(π, ρᵢ, e^{2πi ρᵢ}, E₄(ρᵢ), E₆(ρᵢ))` and `(π, ρᵢ, e^{2πi ρᵢ}, j(ρᵢ), j'(ρᵢ))`
are algebraically independent over `Qbar`, with no nontrivial `ℚ`-linear relation among
`1, ρ₁,...,ρ_m` and no two `GL₂⁺(ℚ)`-equivalent. -/
theorem cor_1_6_e2_zeros (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M)
    {m : ℕ} (hm : 0 < m) (ρ : Fin m → ℂ)
    (hρH : ∀ i, InH (ρ i))
    (hModZ : ∀ i j, i ≠ j → ∀ k : ℤ, ρ i - ρ j ≠ (k : ℂ))
    (hZero : ∀ i, M.E2 (ρ i) = 0) :
    (∀ i, ¬ IsCM (ρ i)) ∧
    (∀ i j, i ≠ j → ¬ IsIsogenous (ρ i) (ρ j)) ∧
    LinearIndependent ℚ (Fin.cons (1 : ℂ) ρ) ∧
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (fun p : Fin m × Fin 4 =>
        match p.2 with
        | ⟨0, _⟩ => ρ p.1
        | ⟨1, _⟩ => qNome (ρ p.1)
        | ⟨2, _⟩ => M.E4 (ρ p.1)
        | ⟨3, _⟩ => M.E6 (ρ p.1))) ∧
    AlgIndepQbar (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (fun p : Fin m × Fin 4 =>
        match p.2 with
        | ⟨0, _⟩ => ρ p.1
        | ⟨1, _⟩ => qNome (ρ p.1)
        | ⟨2, _⟩ => M.j (ρ p.1)
        | ⟨3, _⟩ => M.j' (ρ p.1))) :=
  Proofs.cor_1_6_e2_zeros_proof M L62 E hm ρ hρH hModZ hZero

/-- **Remark 6.4 (Sebbar's Conjecture 13.2 for non-CM lattices and `E₂`-zeros):**
1. For any non-CM `τ ∈ ℍ` and any lattice basis `(ω₁, ω₂)` with `ω₂/ω₁ = τ` and
   quasi-periods `(η₁, η₂)` satisfying `ω₂ η₁ - ω₁ η₂ = θ` and homothety scaling to a
   Legendre model `E_λ` (`j_Leg(λ) = j(τ)`), `trdeg_{Qbar} Qbar(τ, q(τ), j(τ), ω₁, ω₂, η₁, η₂) ≥ 4`.
2. At any zero `ρ ∈ ℍ` of `E₂`, `trdeg_{Qbar} Qbar(π, ρ, q(ρ), j(ρ)) = 4`. -/
theorem rem_6_4_sebbar (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M) :
    (∀ (τ lam ω₁ ω₂ η₁ η₂ κ : ℂ),
      InH τ → ¬ IsCM τ → lam ≠ 0 → lam ≠ 1 →
      jLeg lam = M.j τ → ω₁ ≠ 0 → ω₂ / ω₁ = τ → κ ≠ 0 →
      ω₂ * η₁ - ω₁ * η₂ = theta →
      g2Leg lam = theta ^ 4 / (12 * (κ * ω₁) ^ 4) * M.E4 τ →
      g3Leg lam = -(theta ^ 6 / (216 * (κ * ω₁) ^ 6)) * M.E6 τ →
      κ⁻¹ * η₁ = -(theta ^ 2 / (12 * (κ * ω₁))) * M.E2 τ →
      κ⁻¹ * η₂ = τ * (κ⁻¹ * η₁) - theta / (κ * ω₁) →
      (4 : Cardinal) ≤ trdegQbar {τ, qNome τ, M.j τ, ω₁, ω₂, η₁, η₂}) ∧
    (∀ (ρ : ℂ), InH ρ → M.E2 ρ = 0 →
      trdegQbar {(Real.pi : ℂ), ρ, qNome ρ, M.j ρ} = 4) :=
  Proofs.rem_6_4_sebbar_proof M L62 E

end ModularSchanuel.Paper
