/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import ModularSchanuel.Defs.Inputs
public import ModularSchanuel.Proofs.TrdegLib
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 6.1: Exact Ramanujan Derivative Conversion (Lemma 6.1) & CM `E₂`-Algebraicity (Lemma 6.2(3))

1. `lem_6_1_ramanujan_proof`: differentiates `j = 1728 E₄³ / (E₄³ - E₆²)` twice on the open
   upper half-plane `ℍ` using Mathlib `HasDerivAt` + Ramanujan's 3 ODEs, proving all
   derivative conversion formulas and both rational field equalities
   `ℚ(j, j', j'') = ℚ(θ E₂, θ² E₄, θ³ E₆)` and `ℚ(J, DJ, D²J) = ℚ(E₂, E₄, E₆)`.
2. `lem_6_2_FM_CM_proof`: proves `trdeg_{Qbar} Qbar(E₄(τ), E₆(τ)) ≤ 1` and
   `E₂(τ)` algebraic over `Qbar(π, E₄(τ), E₆(τ))` at any CM point `τ ∈ ℍ` from
   `ClassicalModularTheory` and the explicit open paper step `OpenPaperLemma62`.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Proofs

open ModularSchanuel ModularSchanuel.TrdegLib

/-! ## Part 1: Lemma 6.1 (Genuine `deriv` differentiation of `j` via Ramanujan's ODEs) -/

lemma isOpen_inH : IsOpen {z : ℂ | InH z} :=
  isOpen_lt continuous_const Complex.continuous_im

lemma inH_mem_nhds {τ : ℂ} (hH : InH τ) : {z : ℂ | InH z} ∈ nhds τ :=
  isOpen_inH.mem_nhds hH

lemma E4_ne_zero_of_j_ne_zero (M : ClassicalModularTheory) {τ : ℂ}
    (hH : InH τ) (hj0 : M.j τ ≠ 0) : M.E4 τ ≠ 0 := by
  intro h
  apply hj0
  rw [M.j_def τ hH, h]
  simp

lemma E6_ne_zero_of_j_ne_1728 (M : ClassicalModularTheory) {τ : ℂ}
    (hH : InH τ) (hj1728 : M.j τ ≠ 1728) : M.E6 τ ≠ 0 := by
  intro h
  apply hj1728
  have hΔ := M.delta_ne_zero τ hH
  rw [h] at hΔ
  have hE43 : M.E4 τ ^ 3 ≠ 0 := by simpa using hΔ
  rw [M.j_def τ hH, h]
  field_simp [hE43]
  ring

lemma hasDerivAt_E4 (M : ClassicalModularTheory) {τ : ℂ} (hH : InH τ) :
    HasDerivAt M.E4 (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)) τ := by
  have hd := (M.diff_E4 τ hH).hasDerivAt
  have hEq : deriv M.E4 τ = theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3) := by
    have hram := M.ram_E4 τ hH
    rw [div_eq_iff theta_ne_zero] at hram
    linear_combination hram
  rwa [hEq] at hd

lemma hasDerivAt_E6 (M : ClassicalModularTheory) {τ : ℂ} (hH : InH τ) :
    HasDerivAt M.E6 (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2)) τ := by
  have hd := (M.diff_E6 τ hH).hasDerivAt
  have hEq : deriv M.E6 τ = theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2) := by
    have hram := M.ram_E6 τ hH
    rw [div_eq_iff theta_ne_zero] at hram
    linear_combination hram
  rwa [hEq] at hd

/-- First derivative of `j` on `ℍ` derived directly from `M.j_def` and Ramanujan's ODEs:
`deriv M.j τ = -theta * 1728 * E₄(τ)² * E₆(τ) / (E₄(τ)³ - E₆(τ)²)`. -/
lemma deriv_j_eq (M : ClassicalModularTheory) {τ : ℂ} (hH : InH τ) :
    deriv M.j τ =
      -theta * 1728 * M.E4 τ ^ 2 * M.E6 τ / (M.E4 τ ^ 3 - M.E6 τ ^ 2) := by
  let f : ℂ → ℂ := fun z => 1728 * M.E4 z ^ 3 / (M.E4 z ^ 3 - M.E6 z ^ 2)
  have hEq : M.j =ᶠ[nhds τ] f :=
    Filter.eventually_of_mem (inH_mem_nhds hH) (fun z hz => M.j_def z hz)
  rw [hEq.deriv_eq]
  have hE4d := hasDerivAt_E4 M hH
  have hE6d := hasDerivAt_E6 M hH
  have hE43 : HasDerivAt (fun z => M.E4 z ^ 3)
      (3 * M.E4 τ ^ 2 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3))) τ := by
    simpa [Nat.cast_ofNat] using hE4d.fun_pow 3
  have hE62 : HasDerivAt (fun z => M.E6 z ^ 2)
      (2 * M.E6 τ ^ 1 * (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2))) τ := by
    simpa [Nat.cast_ofNat] using hE6d.fun_pow 2
  have hnum : HasDerivAt (fun z => 1728 * M.E4 z ^ 3)
      (1728 * (3 * M.E4 τ ^ 2 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)))) τ :=
    hE43.const_mul 1728
  have hden : HasDerivAt (fun z => M.E4 z ^ 3 - M.E6 z ^ 2)
      (3 * M.E4 τ ^ 2 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)) -
        2 * M.E6 τ ^ 1 * (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2))) τ :=
    hE43.sub hE62
  have hΔ := M.delta_ne_zero τ hH
  have hf := hnum.fun_div hden hΔ
  rw [hf.deriv]
  field_simp [hΔ]
  ring

/-- Second derivative of `j` on `ℍ` derived directly by differentiating `deriv_j_eq`. -/
lemma deriv_deriv_j_eq (M : ClassicalModularTheory) {τ : ℂ} (hH : InH τ) :
    deriv (deriv M.j) τ =
      -theta ^ 2 * 1728 * M.E4 τ *
        (M.E2 τ * M.E4 τ * M.E6 τ - 3 * M.E4 τ ^ 3 - 4 * M.E6 τ ^ 2) /
        (6 * (M.E4 τ ^ 3 - M.E6 τ ^ 2)) := by
  let g : ℂ → ℂ := fun z =>
    -theta * 1728 * M.E4 z ^ 2 * M.E6 z / (M.E4 z ^ 3 - M.E6 z ^ 2)
  have hEq : deriv M.j =ᶠ[nhds τ] g :=
    Filter.eventually_of_mem (inH_mem_nhds hH) (fun z hz => deriv_j_eq M hz)
  rw [hEq.deriv_eq]
  have hE4d := hasDerivAt_E4 M hH
  have hE6d := hasDerivAt_E6 M hH
  have hE42 : HasDerivAt (fun z => M.E4 z ^ 2)
      (2 * M.E4 τ ^ 1 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3))) τ := by
    simpa [Nat.cast_ofNat] using hE4d.fun_pow 2
  have hE43 : HasDerivAt (fun z => M.E4 z ^ 3)
      (3 * M.E4 τ ^ 2 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3))) τ := by
    simpa [Nat.cast_ofNat] using hE4d.fun_pow 3
  have hE62 : HasDerivAt (fun z => M.E6 z ^ 2)
      (2 * M.E6 τ ^ 1 * (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2))) τ := by
    simpa [Nat.cast_ofNat] using hE6d.fun_pow 2
  have hnum0 : HasDerivAt (fun z => -theta * 1728 * M.E4 z ^ 2)
      (-theta * 1728 * (2 * M.E4 τ ^ 1 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)))) τ :=
    hE42.const_mul (-theta * 1728)
  have hnum : HasDerivAt (fun z => -theta * 1728 * M.E4 z ^ 2 * M.E6 z)
      ((-theta * 1728 * (2 * M.E4 τ ^ 1 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)))) * M.E6 τ +
        (-theta * 1728 * M.E4 τ ^ 2) * (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2))) τ :=
    hnum0.mul hE6d
  have hden : HasDerivAt (fun z => M.E4 z ^ 3 - M.E6 z ^ 2)
      (3 * M.E4 τ ^ 2 * (theta * ((M.E2 τ * M.E4 τ - M.E6 τ) / 3)) -
        2 * M.E6 τ ^ 1 * (theta * ((M.E2 τ * M.E6 τ - M.E4 τ ^ 2) / 2))) τ :=
    hE43.sub hE62
  have hΔ := M.delta_ne_zero τ hH
  have hg := hnum.fun_div hden hΔ
  rw [hg.deriv]
  field_simp [hΔ]
  ring

lemma lem_6_1_ramanujan_proof (M : ClassicalModularTheory) (τ : ℂ)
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
      IntermediateField.adjoin ℚ {M.E2 τ, M.E4 τ, M.E6 τ} := by
  dsimp only
  have hθ : theta ≠ 0 := theta_ne_zero
  have hΔ : M.E4 τ ^ 3 - M.E6 τ ^ 2 ≠ 0 := M.delta_ne_zero τ hH
  have hE4 : M.E4 τ ≠ 0 := E4_ne_zero_of_j_ne_zero M hH hj0
  have hE6 : M.E6 τ ≠ 0 := E6_ne_zero_of_j_ne_1728 M hH hj1728
  have hJ : M.J (qNome τ) = M.j τ := M.J_qNome τ hH
  have hj' : M.j' τ = -theta * 1728 * M.E4 τ ^ 2 * M.E6 τ / (M.E4 τ ^ 3 - M.E6 τ ^ 2) := by
    rw [M.j'_def τ hH, deriv_j_eq M hH]
  have hj'' : M.j'' τ =
      -theta ^ 2 * 1728 * M.E4 τ *
        (M.E2 τ * M.E4 τ * M.E6 τ - 3 * M.E4 τ ^ 3 - 4 * M.E6 τ ^ 2) /
        (6 * (M.E4 τ ^ 3 - M.E6 τ ^ 2)) := by
    rw [M.j''_def τ hH, deriv_deriv_j_eq M hH]
  have hDJ : M.DJ (qNome τ) = -1728 * M.E4 τ ^ 2 * M.E6 τ / (M.E4 τ ^ 3 - M.E6 τ ^ 2) := by
    rw [M.DJ_qNome τ hH, deriv_j_eq M hH]
    field_simp [hθ, hΔ]
  have hD2J : M.D2J (qNome τ) =
      -1728 * M.E4 τ *
        (M.E2 τ * M.E4 τ * M.E6 τ - 3 * M.E4 τ ^ 3 - 4 * M.E6 τ ^ 2) /
        (6 * (M.E4 τ ^ 3 - M.E6 τ ^ 2)) := by
    rw [M.D2J_qNome τ hH, deriv_deriv_j_eq M hH]
    field_simp [hθ, hΔ]
  have hj'_ne : M.j' τ ≠ 0 := by
    rw [hj']
    refine div_ne_zero ?_ hΔ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hθ) (by norm_num)) (pow_ne_zero 2 hE4)) hE6
  have hDJ_ne : M.DJ (qNome τ) ≠ 0 := by
    rw [hDJ]
    refine div_ne_zero ?_ hΔ
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hE4)) hE6
  have hj_sub : M.j τ - 1728 ≠ 0 := sub_ne_zero.mpr hj1728
  have hν : -M.DJ (qNome τ) / M.J (qNome τ) = M.E6 τ / M.E4 τ := by
    rw [hJ, hDJ, M.j_def τ hH]
    field_simp [hE4, hΔ]
  have hν_ne : -M.DJ (qNome τ) / M.J (qNome τ) ≠ 0 := by
    rw [hν]
    exact div_ne_zero hE6 hE4
  have hμ : -M.j' τ / M.j τ = theta * M.E6 τ / M.E4 τ := by
    rw [hj', M.j_def τ hH]
    field_simp [hE4, hΔ]
  have hμ_ne : -M.j' τ / M.j τ ≠ 0 := by
    rw [hμ]
    exact div_ne_zero (mul_ne_zero hθ hE6) hE4
  have hE4_rec : M.E4 τ = (-M.DJ (qNome τ) / M.J (qNome τ)) ^ 2 * M.J (qNome τ) /
      (M.J (qNome τ) - 1728) := by
    rw [hν, hJ]
    have hj_eq := M.j_def τ hH
    rw [hj_eq] at hj_sub ⊢
    field_simp [hE4, hE6, hΔ, hj_sub]
    ring
  have hE6_rec : M.E6 τ = (-M.DJ (qNome τ) / M.J (qNome τ)) * M.E4 τ := by
    rw [hν]
    field_simp [hE4]
  have hE2_rec : M.E2 τ = 6 * M.D2J (qNome τ) / M.DJ (qNome τ) +
      3 * M.E4 τ / (-M.DJ (qNome τ) / M.J (qNome τ)) +
      4 * (-M.DJ (qNome τ) / M.J (qNome τ)) := by
    rw [hν, hD2J, hDJ]
    field_simp [hE4, hE6, hΔ]
    ring
  have hθE4_rec : theta ^ 2 * M.E4 τ = (-M.j' τ / M.j τ) ^ 2 * M.j τ / (M.j τ - 1728) := by
    rw [hμ]
    have hj_eq := M.j_def τ hH
    rw [hj_eq] at hj_sub ⊢
    field_simp [hE4, hE6, hΔ, hj_sub]
    ring
  have hθE6_rec : theta ^ 3 * M.E6 τ = (-M.j' τ / M.j τ) * (theta ^ 2 * M.E4 τ) := by
    rw [hμ]
    field_simp [hE4]
  have hθE2_rec : theta * M.E2 τ = 6 * M.j'' τ / M.j' τ +
      3 * (theta ^ 2 * M.E4 τ) / (-M.j' τ / M.j τ) + 4 * (-M.j' τ / M.j τ) := by
    rw [hμ, hj', hj'']
    field_simp [hθ, hE4, hE6, hΔ]
    ring
  have hfield_j :
      IntermediateField.adjoin ℚ {M.j τ, M.j' τ, M.j'' τ} =
      IntermediateField.adjoin ℚ {theta * M.E2 τ, theta ^ 2 * M.E4 τ, theta ^ 3 * M.E6 τ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      set K := IntermediateField.adjoin ℚ {theta * M.E2 τ, theta ^ 2 * M.E4 τ, theta ^ 3 * M.E6 τ}
      have h1 : theta * M.E2 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have h2 : theta ^ 2 * M.E4 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have h3 : theta ^ 3 * M.E6 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hj_mem : M.j τ ∈ K := by
        have hEq : M.j τ = 1728 * (theta ^ 2 * M.E4 τ) ^ 3 /
            ((theta ^ 2 * M.E4 τ) ^ 3 - (theta ^ 3 * M.E6 τ) ^ 2) := by
          rw [M.j_def τ hH]
          field_simp [hθ, hΔ]
        rw [hEq]
        exact K.div_mem (K.mul_mem (K.natCast_mem 1728) (K.pow_mem h2 3))
          (K.sub_mem (K.pow_mem h2 3) (K.pow_mem h3 2))
      have hμ_mem : -M.j' τ / M.j τ ∈ K := by
        have hEq : -M.j' τ / M.j τ = (theta ^ 3 * M.E6 τ) / (theta ^ 2 * M.E4 τ) := by
          rw [hμ]; field_simp [hθ, hE4]
        rw [hEq]
        exact K.div_mem h3 h2
      have hj'_mem : M.j' τ ∈ K := by
        have hEq : M.j' τ = -((-M.j' τ / M.j τ) * M.j τ) := by
          field_simp [hj0]
        rw [hEq]
        exact K.neg_mem (K.mul_mem hμ_mem hj_mem)
      have hj''_mem : M.j'' τ ∈ K := by
        have hEq : M.j'' τ = (M.j' τ / 6) *
            (theta * M.E2 τ - 3 * (theta ^ 2 * M.E4 τ) / (-M.j' τ / M.j τ) -
              4 * (-M.j' τ / M.j τ)) := by
          rw [hθE2_rec]
          field_simp [hj'_ne]
          ring
        rw [hEq]
        refine K.mul_mem (K.div_mem hj'_mem (K.natCast_mem 6)) ?_
        exact K.sub_mem
          (K.sub_mem h1 (K.div_mem (K.mul_mem (K.natCast_mem 3) h2) hμ_mem))
          (K.mul_mem (K.natCast_mem 4) hμ_mem)
      rcases hx with rfl | rfl | rfl
      · exact hj_mem
      · exact hj'_mem
      · exact hj''_mem
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      set K := IntermediateField.adjoin ℚ {M.j τ, M.j' τ, M.j'' τ}
      have hj_mem : M.j τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hj'_mem : M.j' τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hj''_mem : M.j'' τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hμ_mem : -M.j' τ / M.j τ ∈ K := K.div_mem (K.neg_mem hj'_mem) hj_mem
      have h2 : theta ^ 2 * M.E4 τ ∈ K := by
        rw [hθE4_rec]
        exact K.div_mem (K.mul_mem (K.pow_mem hμ_mem 2) hj_mem)
          (K.sub_mem hj_mem (K.natCast_mem 1728))
      have h3 : theta ^ 3 * M.E6 τ ∈ K := by
        rw [hθE6_rec]
        exact K.mul_mem hμ_mem h2
      have h1 : theta * M.E2 τ ∈ K := by
        rw [hθE2_rec]
        exact K.add_mem
          (K.add_mem (K.div_mem (K.mul_mem (K.natCast_mem 6) hj''_mem) hj'_mem)
            (K.div_mem (K.mul_mem (K.natCast_mem 3) h2) hμ_mem))
          (K.mul_mem (K.natCast_mem 4) hμ_mem)
      rcases hx with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hfield_J :
      IntermediateField.adjoin ℚ {M.J (qNome τ), M.DJ (qNome τ), M.D2J (qNome τ)} =
      IntermediateField.adjoin ℚ {M.E2 τ, M.E4 τ, M.E6 τ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      set K := IntermediateField.adjoin ℚ {M.E2 τ, M.E4 τ, M.E6 τ}
      have h1 : M.E2 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have h2 : M.E4 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have h3 : M.E6 τ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hJ_mem : M.J (qNome τ) ∈ K := by
        rw [hJ, M.j_def τ hH]
        exact K.div_mem (K.mul_mem (K.natCast_mem 1728) (K.pow_mem h2 3))
          (K.sub_mem (K.pow_mem h2 3) (K.pow_mem h3 2))
      have hν_mem : -M.DJ (qNome τ) / M.J (qNome τ) ∈ K := by
        rw [hν]; exact K.div_mem h3 h2
      have hDJ_mem : M.DJ (qNome τ) ∈ K := by
        have hEq : M.DJ (qNome τ) = -((-M.DJ (qNome τ) / M.J (qNome τ)) * M.J (qNome τ)) := by
          rw [hJ]; field_simp [hj0]
        rw [hEq]
        exact K.neg_mem (K.mul_mem hν_mem hJ_mem)
      have hD2J_mem : M.D2J (qNome τ) ∈ K := by
        have hEq : M.D2J (qNome τ) = (M.DJ (qNome τ) / 6) *
            (M.E2 τ - 3 * M.E4 τ / (-M.DJ (qNome τ) / M.J (qNome τ)) -
              4 * (-M.DJ (qNome τ) / M.J (qNome τ))) := by
          rw [hE2_rec]
          field_simp [hDJ_ne]
          ring
        rw [hEq]
        refine K.mul_mem (K.div_mem hDJ_mem (K.natCast_mem 6)) ?_
        exact K.sub_mem
          (K.sub_mem h1 (K.div_mem (K.mul_mem (K.natCast_mem 3) h2) hν_mem))
          (K.mul_mem (K.natCast_mem 4) hν_mem)
      rcases hx with rfl | rfl | rfl
      · exact hJ_mem
      · exact hDJ_mem
      · exact hD2J_mem
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      set K := IntermediateField.adjoin ℚ {M.J (qNome τ), M.DJ (qNome τ), M.D2J (qNome τ)}
      have hJ_mem : M.J (qNome τ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hDJ_mem : M.DJ (qNome τ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hD2J_mem : M.D2J (qNome τ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
      have hν_mem : -M.DJ (qNome τ) / M.J (qNome τ) ∈ K := K.div_mem (K.neg_mem hDJ_mem) hJ_mem
      have h2 : M.E4 τ ∈ K := by
        rw [hE4_rec]
        exact K.div_mem (K.mul_mem (K.pow_mem hν_mem 2) hJ_mem)
          (K.sub_mem hJ_mem (K.natCast_mem 1728))
      have h3 : M.E6 τ ∈ K := by
        rw [hE6_rec]
        exact K.mul_mem hν_mem h2
      have h1 : M.E2 τ ∈ K := by
        rw [hE2_rec]
        exact K.add_mem
          (K.add_mem (K.div_mem (K.mul_mem (K.natCast_mem 6) hD2J_mem) hDJ_mem)
            (K.div_mem (K.mul_mem (K.natCast_mem 3) h2) hν_mem))
          (K.mul_mem (K.natCast_mem 4) hν_mem)
      rcases hx with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  exact ⟨hμ, hμ_ne, hν, hν_ne, hθE4_rec, hθE6_rec, hθE2_rec, hE4_rec, hE6_rec, hE2_rec,
    hfield_j, hfield_J⟩

/-! ## Part 2: Lemma 6.2(3) (CM `E₂`-algebraicity & `trdeg {E₄, E₆} ≤ 1`) -/

/-- Any complex number satisfying `FMVal`'s monic polynomial equation over `Qbar[E₄, E₆]`
is algebraic over `Qbar(E₄(τ), E₆(τ))`. -/
lemma isAlgOverQbar_FMVal (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    {A : Matrix (Fin 2) (Fin 2) ℚ} (hdet : 0 < A.det) {τ : ℂ} (hH : InH τ) :
    IsAlgOverQbar {M.E4 τ, M.E6 τ} (FMVal M.E2 A τ) := by
  rcases L62.FM_monic_poly A hdet with ⟨D, e, hD, _, hroot, _⟩
  let K := IntermediateField.adjoin Qbar ({M.E4 τ, M.E6 τ} : Set ℂ)
  have hE4_mem : M.E4 τ ∈ K := IntermediateField.subset_adjoin Qbar _ (by simp)
  have hE6_mem : M.E6 τ ∈ K := IntermediateField.subset_adjoin Qbar _ (by simp)
  have heval_mem : ∀ k : ℕ, MvPolynomial.aeval (R := Qbar) ![M.E4 τ, M.E6 τ] (e k) ∈ K := by
    intro k
    induction e k using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem K a
    | add p q hp hq =>
      rw [map_add]; exact K.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      fin_cases i
      · exact K.mul_mem hp hE4_mem
      · exact K.mul_mem hp hE6_mem
  let p : Polynomial K :=
    Polynomial.X ^ D +
      ∑ k ∈ Finset.Icc 1 D,
        Polynomial.C (⟨(-1 : ℂ) ^ k * MvPolynomial.aeval (R := Qbar) ![M.E4 τ, M.E6 τ] (e k),
          K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) k) (heval_mem k)⟩ : K) *
          Polynomial.X ^ (D - k)
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    have hcoeff := congr_arg (fun f => Polynomial.coeff f D) hp0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    have hsum0 : ∑ k ∈ Finset.Icc 1 D,
        (if D = D - k then (⟨(-1 : ℂ) ^ k * MvPolynomial.aeval (R := Qbar) ![M.E4 τ, M.E6 τ] (e k),
          K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) k) (heval_mem k)⟩ : K) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : D ≠ D - k := by omega
      simp [hne]
    rw [hsum0, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  · simp only [p, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    exact hroot τ hH

/-- At any CM point `τ ∈ ℍ`, `τ ∈ Qbar`, and `u, v ∈ ℚ` with `τ² + u τ + v = 0` satisfy `0 < v`. -/
lemma cm_params_pos {τ : ℂ} (hH : InH τ) {u v : ℚ}
    (hquad : τ ^ 2 + (u : ℂ) * τ + (v : ℂ) = 0) :
    0 < v ∧ τ ∈ Qbar ∧ (v : ℂ) / τ ^ 2 - 1 ≠ 0 := by
  have him := congr_arg Complex.im hquad
  simp only [Complex.add_im, Complex.mul_im, sq, Complex.ratCast_re, Complex.ratCast_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have hre_eq : 2 * τ.re + (u : ℝ) = 0 := by
    have : (2 * τ.re + (u : ℝ)) * τ.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hH)
  have hre := congr_arg Complex.re hquad
  simp only [Complex.add_re, Complex.mul_re, sq, Complex.ratCast_re, Complex.ratCast_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  have hvR : 0 < (v : ℝ) := by
    have hτim2 : 0 < τ.im * τ.im := mul_pos hH hH
    have hre2 : τ.re = -(u : ℝ) / 2 := by linarith
    rw [hre2] at hre
    nlinarith [sq_nonneg (u : ℝ)]
  have hv : 0 < v := Rat.cast_pos.mp hvR
  have hτ_Qbar : τ ∈ Qbar := by
    change IsAlgebraic ℚ τ
    refine ⟨Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v, ?_, ?_⟩
    · intro h0
      have hc := congr_arg (fun f => Polynomial.coeff f 2) h0
      simp at hc
    · simpa [Polynomial.aeval_def] using hquad
  have hτ_ne : τ ≠ 0 := by
    intro h0; rw [h0] at hH; simp [InH] at hH
  have hcoeff_ne : (v : ℂ) / τ ^ 2 - 1 ≠ 0 := by
    intro h0
    have hsq : τ ^ 2 = (v : ℂ) := by
      have h1 : (v : ℂ) / τ ^ 2 = 1 := sub_eq_zero.mp h0
      exact ((div_eq_one_iff_eq (pow_ne_zero 2 hτ_ne)).mp h1).symm
    have hsq_im := congr_arg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.ratCast_im] at hsq_im
    have hτre0 : τ.re = 0 := by
      have : 2 * τ.re * τ.im = 0 := by linarith
      have : τ.re * τ.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hH)
    have hsq_re := congr_arg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.ratCast_re, hτre0, mul_zero, zero_sub] at hsq_re
    have : 0 < τ.im * τ.im := mul_pos hH hH
    linarith
  exact ⟨hv, hτ_Qbar, hcoeff_ne⟩

lemma lem_6_2_FM_CM_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (τ : ℂ) (hCM : IsCM τ) :
    trdegQbar {M.E4 τ, M.E6 τ} ≤ 1 ∧
    IsAlgOverQbar {(Real.pi : ℂ), M.E4 τ, M.E6 τ} (M.E2 τ) := by
  rcases hCM with ⟨hH, u, v, hquad⟩
  have hCM' : IsCM τ := ⟨hH, u, v, hquad⟩
  have hjQ : M.j τ ∈ Qbar := M.cm_j_mem_Qbar τ hCM'
  have htrdeg : trdegQbar {M.E4 τ, M.E6 τ} ≤ 1 := by
    by_cases hE4 : M.E4 τ = 0
    · have hle : trdegQbar {M.E4 τ, M.E6 τ} ≤ trdegQbar {M.E6 τ} := by
        apply trdegQbar_le_of_isAlg
        intro x hx
        rcases hx with rfl | rfl
        · rw [hE4]; exact isAlgOverQbar_of_mem_Qbar Qbar.zero_mem
        · exact isAlgOverQbar_of_mem_set rfl
      exact hle.trans (by simpa using trdegQbar_le_cardinalMk ({M.E6 τ} : Set ℂ))
    · have hj0 : M.j τ ≠ 0 := by
        rw [M.j_def τ hH]
        exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hE4)) (M.delta_ne_zero τ hH)
      have hE6_alg : IsAlgOverQbar {M.E4 τ} (M.E6 τ) := by
        have hpow : M.E6 τ ^ 2 = ((M.j τ - 1728) / M.j τ) * M.E4 τ ^ 3 := by
          have hΔ := M.delta_ne_zero τ hH
          have hjdef := M.j_def τ hH
          rw [hjdef] at hj0 ⊢
          field_simp [hΔ, hj0, hE4]
          ring
        refine isAlgOverQbar_of_pow_eq (n := 2) (by norm_num) hpow ?_
        apply isAlgOverQbar_of_mem
        set K := IntermediateField.adjoin Qbar ({M.E4 τ} : Set ℂ)
        have h1 : M.j τ ∈ K := IntermediateField.algebraMap_mem K ⟨M.j τ, hjQ⟩
        have h2 : M.E4 τ ∈ K := IntermediateField.subset_adjoin Qbar _ rfl
        exact K.mul_mem (K.div_mem (K.sub_mem h1 (K.natCast_mem 1728)) h1) (K.pow_mem h2 3)
      have hle : trdegQbar {M.E4 τ, M.E6 τ} ≤ trdegQbar {M.E4 τ} := by
        apply trdegQbar_le_of_isAlg
        intro x hx
        rcases hx with rfl | rfl
        · exact isAlgOverQbar_of_mem_set rfl
        · exact hE6_alg
      exact hle.trans (by simpa using trdegQbar_le_cardinalMk ({M.E4 τ} : Set ℂ))
  -- Part 2: E₂(τ) algebraic over Qbar(π, E₄(τ), E₆(τ))
  rcases cm_params_pos hH hquad with ⟨hv, hτQ, hcoeff_ne⟩
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![-u, -v], ![1, 0]]
  have hAdet : 0 < A.det := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hτ_ne : τ ≠ 0 := by
    intro h0; rw [h0] at hH; simp [InH] at hH
  have hmob : mobiusAct A τ = τ := by
    unfold mobiusAct
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_neg, Rat.cast_one,
      Rat.cast_zero, one_mul, add_zero]
    rw [div_eq_iff hτ_ne]
    linear_combination -hquad
  have hFM_eq : FMVal M.E2 A τ = ((v : ℂ) / τ ^ 2 - 1) * M.E2 τ - 12 / (theta * τ) := by
    unfold FMVal
    rw [hmob]
    have hAdet_eq : (A.det : ℂ) = (v : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hAdet_eq]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_one, Rat.cast_zero,
      one_mul, add_zero, mul_one]
    field_simp [hτ_ne, theta_ne_zero]
  have hFM_alg : IsAlgOverQbar {(Real.pi : ℂ), M.E4 τ, M.E6 τ} (FMVal M.E2 A τ) :=
    isAlgOverQbar_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
      (isAlgOverQbar_FMVal M L62 hAdet hH)
  have hE2_eq : M.E2 τ = (FMVal M.E2 A τ + 12 / (theta * τ)) / ((v : ℂ) / τ ^ 2 - 1) := by
    rw [eq_div_iff hcoeff_ne, hFM_eq]
    ring
  have hE2_alg : IsAlgOverQbar {(Real.pi : ℂ), M.E4 τ, M.E6 τ} (M.E2 τ) := by
    set S : Set ℂ := {(Real.pi : ℂ), M.E4 τ, M.E6 τ}
    have hθ_alg : IsAlgOverQbar S theta := by
      apply isAlgOverQbar_of_mem
      set K := IntermediateField.adjoin Qbar S
      have hπ : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin Qbar S (by simp [S])
      have hI : Complex.I ∈ K := IntermediateField.algebraMap_mem K ⟨Complex.I, I_mem_Qbar⟩
      exact K.mul_mem (K.mul_mem (K.natCast_mem 2) hπ) hI
    have hτ_alg : IsAlgOverQbar S τ := isAlgOverQbar_of_mem_Qbar hτQ
    have hv_alg : IsAlgOverQbar S (v : ℂ) := isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar v)
    rw [hE2_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    exact (hFM_alg.add ((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)).mul (hθ_alg.mul hτ_alg).inv)).mul
      ((hv_alg.mul (hτ_alg.pow 2).inv).sub isAlgebraic_one).inv
  exact ⟨htrdeg, hE2_alg⟩

end ModularSchanuel.Proofs
