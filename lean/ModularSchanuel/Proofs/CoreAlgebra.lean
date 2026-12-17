/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import ModularSchanuel.Defs.Inputs
public import ModularSchanuel.Proofs.TrdegLib
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proofs of Core Algebraic & Combinatorial Lemmas (Sections 2--5, 7) and Theorem 1.1

Every Part I theorem (`lem_2_1_per_eis` through `thm_1_7_split_induction`) is proved
unconditionally from standard Mathlib foundations. `thm_1_1_main1_proved` derives
Theorem 1.1 from `Main1PaperEngine` by extracting a `ℚ`-basis of the toric span.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Proofs

open scoped Classical
open ModularSchanuel ModularSchanuel.TrdegLib Set

/-! ## Helper: closure of `IsAlgOverQbar S` under field operations -/

private lemma alg_div {S : Set ℂ} {a b : ℂ} (ha : IsAlgOverQbar S a) (hb : IsAlgOverQbar S b) :
    IsAlgOverQbar S (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

private lemma alg_sum {S : Set ℂ} {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgOverQbar S (f i)) : IsAlgOverQbar S (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [IsAlgOverQbar, isAlgebraic_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma alg_prod {S : Set ℂ} {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgOverQbar S (f i)) : IsAlgOverQbar S (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [IsAlgOverQbar, isAlgebraic_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma alg_zpow {S : Set ℂ} {a : ℂ} (ha : IsAlgOverQbar S a) (k : ℤ) :
    IsAlgOverQbar S (a ^ k) := by
  cases k with
  | ofNat n => change IsAlgOverQbar S (a ^ (n : ℤ)); rw [zpow_natCast]; exact ha.pow n
  | negSucc n => rw [zpow_negSucc]; exact (ha.pow (n + 1)).inv

/-! ## Lemma 2.1: Universal period--Eisenstein field equivalence -/

lemma deltaLeg_eq (lam : ℂ) : deltaLeg lam = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
  unfold deltaLeg g2Leg g3Leg
  ring

lemma deltaLeg_ne_zero {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) : deltaLeg lam ≠ 0 := by
  rw [deltaLeg_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))
    (pow_ne_zero 2 (sub_ne_zero.mpr h1))

lemma g2Leg_or_g3Leg_ne_zero {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    g2Leg lam ≠ 0 ∨ g3Leg lam ≠ 0 := by
  by_contra h
  push Not at h
  have hd := deltaLeg_ne_zero h0 h1
  unfold deltaLeg at hd
  rw [h.1, h.2] at hd
  simp at hd

theorem lem_2_1_per_eis_proved
    (τ lam E2v E4v E6v ω₁ ω₂ η₁ η₂ : ℂ)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (_hΔ : E4v ^ 3 - E6v ^ 2 ≠ 0)
    (hj : jLeg lam = 1728 * E4v ^ 3 / (E4v ^ 3 - E6v ^ 2))
    (hω₁ : ω₁ ≠ 0) (hτ : ω₂ / ω₁ = τ)
    (_hLeg : ω₂ * η₁ - ω₁ * η₂ = theta)
    (hg2 : g2Leg lam = theta ^ 4 / (12 * ω₁ ^ 4) * E4v)
    (hg3 : g3Leg lam = -(theta ^ 6 / (216 * ω₁ ^ 6)) * E6v)
    (hη1 : η₁ = -(theta ^ 2 / (12 * ω₁)) * E2v)
    (hη2 : η₂ = τ * η₁ - theta / ω₁) :
    SameAlgClosureQbar {(Real.pi : ℂ), τ, E2v, E4v, E6v} {lam, ω₁, ω₂, η₁, η₂, theta} ∧
    trdegQbar {(Real.pi : ℂ), τ, E2v, E4v, E6v} = trdegQbar {lam, ω₁, ω₂, η₁, η₂, theta} := by
  set Smod : Set ℂ := {(Real.pi : ℂ), τ, E2v, E4v, E6v}
  set Sper : Set ℂ := {lam, ω₁, ω₂, η₁, η₂, theta}
  have hθ : theta ≠ 0 := theta_ne_zero
  -- Direction 1: every generator of Smod is in Qbar(Sper), hence algebraic over Sper
  have hMod_in_Per : ∀ x ∈ Smod, IsAlgOverQbar Sper x := by
    have hlam : IsAlgOverQbar Sper lam := isAlgOverQbar_of_mem_set (by simp [Sper])
    have hω1 : IsAlgOverQbar Sper ω₁ := isAlgOverQbar_of_mem_set (by simp [Sper])
    have hω2 : IsAlgOverQbar Sper ω₂ := isAlgOverQbar_of_mem_set (by simp [Sper])
    have hη1m : IsAlgOverQbar Sper η₁ := isAlgOverQbar_of_mem_set (by simp [Sper])
    have hθm : IsAlgOverQbar Sper theta := isAlgOverQbar_of_mem_set (by simp [Sper])
    have hI : IsAlgOverQbar Sper Complex.I := isAlgOverQbar_of_mem_Qbar I_mem_Qbar
    have h2 : IsAlgOverQbar Sper (2 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 2)
    have h12 : IsAlgOverQbar Sper (12 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)
    have h216 : IsAlgOverQbar Sper (216 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 216)
    have h43 : IsAlgOverQbar Sper ((4 / 3 : ℂ)) := by
      have := isAlgOverQbar_of_mem_Qbar (S := Sper) (rat_mem_Qbar (4 / 3))
      simpa using this
    have h427 : IsAlgOverQbar Sper ((4 / 27 : ℂ)) := by
      have := isAlgOverQbar_of_mem_Qbar (S := Sper) (rat_mem_Qbar (4 / 27))
      simpa using this
    have hg2m : IsAlgOverQbar Sper (g2Leg lam) := by
      unfold g2Leg
      exact h43.mul (((hlam.pow 2).sub hlam).add isAlgebraic_one)
    have hg3m : IsAlgOverQbar Sper (g3Leg lam) := by
      unfold g3Leg
      exact (((h427.mul (hlam.sub h2)).mul ((h2.mul hlam).sub isAlgebraic_one)).mul
        (hlam.add isAlgebraic_one))
    intro x hx
    rcases hx with hx | hx | hx | hx | hx
    · rw [hx]
      have hpi : (Real.pi : ℂ) = theta / (2 * Complex.I) := by
        unfold theta; field_simp [Complex.I_ne_zero]
      rw [hpi]; exact alg_div hθm (h2.mul hI)
    · rw [hx, ← hτ]; exact alg_div hω2 hω1
    · rw [hx]
      have hE2 : E2v = -(12 * ω₁ * η₁) / theta ^ 2 := by
        have h1 : η₁ * (12 * ω₁) = -(theta ^ 2) * E2v := by
          rw [hη1]; field_simp [hω₁]
        rw [eq_div_iff (pow_ne_zero 2 hθ)]; linear_combination h1
      rw [hE2]; exact alg_div ((h12.mul hω1).mul hη1m).neg (hθm.pow 2)
    · rw [hx]
      have hE4 : E4v = 12 * ω₁ ^ 4 * g2Leg lam / theta ^ 4 := by
        have h1 : g2Leg lam * (12 * ω₁ ^ 4) = theta ^ 4 * E4v := by
          rw [hg2]; field_simp [hω₁]
        rw [eq_div_iff (pow_ne_zero 4 hθ)]; linear_combination -h1
      rw [hE4]; exact alg_div ((h12.mul (hω1.pow 4)).mul hg2m) (hθm.pow 4)
    · rw [hx]
      have hE6 : E6v = -(216 * ω₁ ^ 6 * g3Leg lam) / theta ^ 6 := by
        have h1 : g3Leg lam * (216 * ω₁ ^ 6) = -(theta ^ 6) * E6v := by
          rw [hg3]; field_simp [hω₁]
        rw [eq_div_iff (pow_ne_zero 6 hθ)]; linear_combination h1
      rw [hE6]; exact alg_div ((h216.mul (hω1.pow 6)).mul hg3m).neg (hθm.pow 6)
  -- Direction 2: every generator of Sper is algebraic over Smod
  have hPer_in_Mod : ∀ x ∈ Sper, IsAlgOverQbar Smod x := by
    have hpi : IsAlgOverQbar Smod (Real.pi : ℂ) := isAlgOverQbar_of_mem_set (by simp [Smod])
    have hτm : IsAlgOverQbar Smod τ := isAlgOverQbar_of_mem_set (by simp [Smod])
    have hE2m : IsAlgOverQbar Smod E2v := isAlgOverQbar_of_mem_set (by simp [Smod])
    have hE4m : IsAlgOverQbar Smod E4v := isAlgOverQbar_of_mem_set (by simp [Smod])
    have hE6m : IsAlgOverQbar Smod E6v := isAlgOverQbar_of_mem_set (by simp [Smod])
    have h2 : IsAlgOverQbar Smod (2 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 2)
    have h12 : IsAlgOverQbar Smod (12 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)
    have h216 : IsAlgOverQbar Smod (216 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 216)
    have h43 : IsAlgOverQbar Smod ((4 / 3 : ℂ)) := by
      have := isAlgOverQbar_of_mem_Qbar (S := Smod) (rat_mem_Qbar (4 / 3))
      simpa using this
    have h427 : IsAlgOverQbar Smod ((4 / 27 : ℂ)) := by
      have := isAlgOverQbar_of_mem_Qbar (S := Smod) (rat_mem_Qbar (4 / 27))
      simpa using this
    have hθm : IsAlgOverQbar Smod theta := by
      unfold theta
      exact (h2.mul hpi).mul (isAlgOverQbar_of_mem_Qbar I_mem_Qbar)
    -- First show lam is algebraic over Smod via jLeg lam = jVal
    have hlam : IsAlgOverQbar Smod lam := by
      let K := IntermediateField.adjoin Qbar Smod
      have hE4K : E4v ∈ K := IntermediateField.subset_adjoin Qbar Smod (by simp [Smod])
      have hE6K : E6v ∈ K := IntermediateField.subset_adjoin Qbar Smod (by simp [Smod])
      let jVal : K := (1728 : K) * ⟨E4v, hE4K⟩ ^ 3 / (⟨E4v, hE4K⟩ ^ 3 - ⟨E6v, hE6K⟩ ^ 2)
      have hjVal_eq : (jVal : ℂ) = 1728 * E4v ^ 3 / (E4v ^ 3 - E6v ^ 2) := by
        simp [jVal]
        rfl
      have hpoly_eq : 256 * (lam ^ 2 - lam + 1) ^ 3 - (jVal : ℂ) * lam ^ 2 * (lam - 1) ^ 2 = 0 := by
        have hj' : 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) = (jVal : ℂ) := by
          rw [hjVal_eq, ← hj]
          unfold jLeg g2Leg
          rw [deltaLeg_eq]
          have h1' : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
          field_simp [hlam0, h1']
          ring
        have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hlam0) (pow_ne_zero 2 (sub_ne_zero.mpr hlam1))
        field_simp [hden] at hj'
        linear_combination hj'
      let p : Polynomial K :=
        Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
        Polynomial.C jVal * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2
      refine isAlgOverQbar_of_poly_eval p ?_ ?_
      · intro hp0
        have hc6 := congr_arg (fun q => Polynomial.coeff q 6) hp0
        have hdeg2 : (Polynomial.C jVal * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2).natDegree ≤ 4 := by
          have : Polynomial.C jVal * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2 =
              Polynomial.C jVal * (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
          rw [this]
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          compute_degree!
        have hc_right : (Polynomial.C jVal * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2).coeff 6 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc_left : (Polynomial.C (256 : K) * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3).coeff 6 = 256 := by
          have hexp : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial K) ^ 3 =
              Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 4 -
              7 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by ring
          rw [hexp, Polynomial.coeff_C_mul]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
        simp only [p, Polynomial.coeff_sub, hc_left, hc_right, sub_zero, Polynomial.coeff_zero] at hc6
        have h256 : (256 : ℂ) = 0 := congr_arg Subtype.val hc6
        norm_num at h256
      · simp only [p, map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
          Polynomial.aeval_X, IntermediateField.algebraMap_apply]
        exact hpoly_eq
    have hg2m : IsAlgOverQbar Smod (g2Leg lam) := by
      unfold g2Leg
      exact h43.mul (((hlam.pow 2).sub hlam).add isAlgebraic_one)
    have hg3m : IsAlgOverQbar Smod (g3Leg lam) := by
      unfold g3Leg
      exact (((h427.mul (hlam.sub h2)).mul ((h2.mul hlam).sub isAlgebraic_one)).mul
        (hlam.add isAlgebraic_one))
    -- Next show ω₁ is algebraic over Smod using g₂(λ) ≠ 0 or g₃(λ) ≠ 0
    have hω1 : IsAlgOverQbar Smod ω₁ := by
      rcases g2Leg_or_g3Leg_ne_zero hlam0 hlam1 with hg20 | hg30
      · have hpow4 : ω₁ ^ 4 = theta ^ 4 * E4v / (12 * g2Leg lam) := by
          have h1 : g2Leg lam * (12 * ω₁ ^ 4) = theta ^ 4 * E4v := by
            rw [hg2]; field_simp [hω₁]
          rw [eq_div_iff (mul_ne_zero (by norm_num) hg20)]; linear_combination h1
        exact isAlgOverQbar_of_pow_eq (n := 4) (by norm_num) hpow4
          (alg_div ((hθm.pow 4).mul hE4m) (h12.mul hg2m))
      · have hpow6 : ω₁ ^ 6 = -(theta ^ 6 * E6v) / (216 * g3Leg lam) := by
          have h1 : g3Leg lam * (216 * ω₁ ^ 6) = -(theta ^ 6 * E6v) := by
            rw [hg3]; field_simp [hω₁]
          rw [eq_div_iff (mul_ne_zero (by norm_num) hg30)]; linear_combination h1
        exact isAlgOverQbar_of_pow_eq (n := 6) (by norm_num) hpow6
          (alg_div (((hθm.pow 6).mul hE6m).neg) (h216.mul hg3m))
    have hω2 : IsAlgOverQbar Smod ω₂ := by
      have : ω₂ = τ * ω₁ := by rw [← hτ]; exact (div_mul_cancel₀ ω₂ hω₁).symm
      rw [this]; exact hτm.mul hω1
    have hη1m : IsAlgOverQbar Smod η₁ := by
      rw [hη1]
      exact (alg_div (hθm.pow 2) (h12.mul hω1)).neg.mul hE2m
    have hη2m : IsAlgOverQbar Smod η₂ := by
      rw [hη2]
      exact (hτm.mul hη1m).sub (alg_div hθm hω1)
    intro x hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]; exact hlam
    · rw [hx]; exact hω1
    · rw [hx]; exact hω2
    · rw [hx]; exact hη1m
    · rw [hx]; exact hη2m
    · rw [hx]; exact hθm
  have hSame : SameAlgClosureQbar Smod Sper := fun z =>
    ⟨fun hz => isAlgOverQbar_trans hMod_in_Per hz,
     fun hz => isAlgOverQbar_trans hPer_in_Mod hz⟩
  exact ⟨hSame, trdegQbar_eq_of_sameAlgClosure hSame⟩

/-! ## Lemma 2.3: Minkowski mod-4 torsion-freeness -/

private lemma matrix_pow_mod4 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (h4 : ∀ i j, (4 : ℤ) ∣ (M - 1) i j) :
    ∀ k : ℕ, ∀ i j, (4 : ℤ) ∣ (M ^ k - 1) i j := by
  intro k
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    have hsplit : M ^ (k + 1) - 1 = (M ^ k - 1) * M + (M - 1) := by
      rw [pow_succ, sub_mul, one_mul, sub_add_sub_cancel]
    rw [hsplit]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine dvd_add ?_ (h4 i j)
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (ih i l) _

private lemma minkowski_mod4_prime {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (h4 : ∀ i j, (4 : ℤ) ∣ (M - 1) i j)
    (p : ℕ) (hp : Nat.Prime p) (hMp : M ^ p = 1) : M = 1 := by
  by_contra hne
  have hex : ∃ i j, (M - 1) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    exact sub_eq_zero.mp (hall i j)
  rcases hex with ⟨i₀, j₀, hne0⟩
  have hnot_big : ¬ (∀ i j, ((2 : ℤ) ^ ((M - 1) i₀ j₀).natAbs) ∣ (M - 1) i j) := by
    intro hbig
    have hdvd := hbig i₀ j₀
    have hle : ((2 : ℤ) ^ ((M - 1) i₀ j₀).natAbs).natAbs ≤ ((M - 1) i₀ j₀).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd hne0
    have hpow : ((2 : ℤ) ^ ((M - 1) i₀ j₀).natAbs).natAbs = 2 ^ ((M - 1) i₀ j₀).natAbs := by
      simp
    rw [hpow] at hle
    exact not_lt_of_ge hle Nat.lt_two_pow_self
  let P : ℕ → Prop := fun s => ∀ i j, ((2 : ℤ) ^ s) ∣ (M - 1) i j
  have hP2 : P 2 := fun i j => by
    norm_num
    exact h4 i j
  have hex_not : ∃ t, ¬ P t := ⟨((M - 1) i₀ j₀).natAbs, hnot_big⟩
  let t0 := Nat.find hex_not
  have ht0_not : ¬ P t0 := Nat.find_spec hex_not
  have ht0_gt2 : 2 < t0 := by
    by_contra hle
    push Not at hle
    have hP_mono : ∀ {a b}, a ≤ b → P b → P a := fun hab hb i j =>
      dvd_trans (pow_dvd_pow (2 : ℤ) hab) (hb i j)
    exact ht0_not (hP_mono hle hP2)
  set s := t0 - 1
  have hs2 : 2 ≤ s := by omega
  have hPs : P s := by
    by_contra hns
    exact Nat.find_min hex_not (by omega) hns
  have hPs1 : ¬ P (s + 1) := by rwa [show s + 1 = t0 by omega]
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => (M - 1) i j / (2 : ℤ) ^ s
  have hM_eq : M = ((2 : ℤ) ^ s) • B + 1 := by
    ext i j
    have hdiv := hPs i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
    have hmul : (2 : ℤ) ^ s * ((M - 1) i j / (2 : ℤ) ^ s) = (M - 1) i j :=
      Int.mul_ediv_cancel' hdiv
    rw [hmul, Matrix.sub_apply]
    ring
  have hB_odd : ∃ i j, ¬ (2 : ℤ) ∣ B i j := by
    by_contra hall
    push Not at hall
    apply hPs1
    intro i j
    rcases hall i j with ⟨c, hc⟩
    have h1 : (M - 1) i j = (2 : ℤ) ^ s * B i j := (Int.mul_ediv_cancel' (hPs i j)).symm
    rw [h1, hc, pow_succ]
    exact ⟨c, by ring⟩
  rcases hB_odd with ⟨ia, ja, hodd⟩
  -- Binomial expansion of (2^s • B + 1)^p = 1
  have hcomm : Commute (((2 : ℤ) ^ s) • B) (1 : Matrix (Fin d) (Fin d) ℤ) := Commute.one_right _
  have hexp : M ^ p = ∑ k ∈ Finset.range (p + 1),
      ((Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k) • (B ^ k) := by
    rw [hM_eq, hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, smul_pow]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, smul_eq_mul,
      apply_ite (fun n : ℕ => (n : ℤ)), Nat.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hp2 : 2 ≤ p := hp.two_le
  have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h01 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 p) := by simp
  have h12 : (1 : ℕ) ∉ Finset.Icc 2 p := by simp
  rw [hrange, Finset.sum_insert h01, Finset.sum_insert h12] at hexp
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul,
    Nat.choose_one_right, pow_one] at hexp
  have hzero : ((p : ℤ) * (2 : ℤ) ^ s) • B +
      ∑ k ∈ Finset.Icc 2 p, ((Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k) • (B ^ k) = 0 := by
    have h1 : 1 + (((p : ℤ) * (2 : ℤ) ^ s) • B +
        ∑ k ∈ Finset.Icc 2 p, ((Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k) • (B ^ k)) = 1 + 0 := by
      rw [add_zero]; exact hexp.symm.trans hMp
    exact add_left_cancel h1
  have hentry : (p : ℤ) * (2 : ℤ) ^ s * B ia ja +
      ∑ k ∈ Finset.Icc 2 p, (Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k * (B ^ k) ia ja = 0 := by
    have h0 := congr_arg (fun A : Matrix (Fin d) (Fin d) ℤ => A ia ja) hzero
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at h0
    exact h0
  rcases eq_or_ne p 2 with rfl | hpne2
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.cast_ofNat] at hentry
    have hdvd : ((2 : ℤ) ^ (s + 2)) ∣ ((2 : ℤ) ^ s) ^ 2 * (B ^ 2) ia ja := by
      rw [← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : s + 2 ≤ s * 2)) _
    have hdiv1 : ((2 : ℤ) ^ (s + 2)) ∣ 2 * (2 : ℤ) ^ s * B ia ja := by
      have : 2 * (2 : ℤ) ^ s * B ia ja = -(((2 : ℤ) ^ s) ^ 2 * (B ^ 2) ia ja) := by linarith
      rw [this]; exact hdvd.neg_right
    have hdiv2 : (2 : ℤ) ^ (s + 1) * 2 ∣ (2 : ℤ) ^ (s + 1) * B ia ja := by
      convert hdiv1 using 1 <;> ring
    exact hodd (Int.dvd_of_mul_dvd_mul_left (by positivity : (2 : ℤ) ^ (s + 1) ≠ 0) hdiv2)
  · have hdvd_tail : ((2 : ℤ) ^ (s + 1)) ∣
        ∑ k ∈ Finset.Icc 2 p, (Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k * (B ^ k) ia ja := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← pow_mul]
      have hsk : s + 1 ≤ s * k := by nlinarith
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hsk) _) _
    have hdiv1 : ((2 : ℤ) ^ (s + 1)) ∣ (p : ℤ) * (2 : ℤ) ^ s * B ia ja := by
      have : (p : ℤ) * (2 : ℤ) ^ s * B ia ja =
          -(∑ k ∈ Finset.Icc 2 p, (Nat.choose p k : ℤ) * ((2 : ℤ) ^ s) ^ k * (B ^ k) ia ja) := by
        linarith
      rw [this]; exact hdvd_tail.neg_right
    have hdiv2 : (2 : ℤ) ^ s * 2 ∣ (2 : ℤ) ^ s * ((p : ℤ) * B ia ja) := by
      convert hdiv1 using 1 <;> ring
    have h2pB : (2 : ℤ) ∣ (p : ℤ) * B ia ja :=
      Int.dvd_of_mul_dvd_mul_left (by positivity : (2 : ℤ) ^ s ≠ 0) hdiv2
    have h2nat : 2 ∣ p * (B ia ja).natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr h2pB
      simpa [Int.natAbs_mul] using h
    rcases Nat.prime_two.dvd_mul.mp h2nat with h2p | h2B
    · rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
      · omega
      · exact hpne2 h2.symm
    · exact hodd (Int.ofNat_dvd_left.mpr h2B)

theorem lem_2_3_minkowski_mod4_proved {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (h4 : ∀ i j, (4 : ℤ) ∣ (M - 1) i j)
    (n : ℕ) (hn : 0 < n) (hMn : M ^ n = 1) :
    M = 1 := by
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simpa using hMn
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      rcases hpdvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hklt : k < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hMk4 : ∀ i j, (4 : ℤ) ∣ (M ^ k - 1) i j := matrix_pow_mod4 M h4 k
      have hMkp : (M ^ k) ^ p = 1 := by
        rw [← pow_mul, mul_comm, ← hk, hMn]
      have hMk1 : M ^ k = 1 := minkowski_mod4_prime (M ^ k) hMk4 p hp hMkp
      exact ih k hklt M h4 hkpos hMk1

/-! ## Lemma 3.2: Weight-2/4 Levi splitting -/

theorem lem_3_2_levi_splitting_proved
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
        fun ν => h.bTor ν - (h.t - 1) * ((3 : F)⁻¹ * w₀ ν)⟩ : AmbElem F N bTot r) ∈ H) := by
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have h3ne : (3 : F) ≠ 0 := by norm_num
  have h4ne : (4 : F) ≠ 0 := by norm_num
  have hinv2I : ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F))⁻¹ =
      (2 : F)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul]
  have hSplit : ∀ (uAb : Fin bTot → Fin 2 → F) (uTor : Fin r → F),
      (⟨fun _ => 1, 1, uAb, uTor⟩ : AmbElem F N bTot r) ∈ H →
      (⟨fun _ => 1, 1, uAb, 0⟩ : AmbElem F N bTot r) ∈ H ∧
      (⟨fun _ => 1, 1, 0, uTor⟩ : AmbElem F N bTot r) ∈ H := by
    intro uAb uTor hu
    let u : AmbElem F N bTot r := ⟨fun _ => 1, 1, uAb, uTor⟩
    let h₀ := ambWeightDilation (N := N) v₀ w₀
    have hconj_mem : ambMul slot (ambMul slot h₀ u) (ambInv slot h₀) ∈ H :=
      hMul _ (hMul _ hh₀ _ hu) _ (hInv _ hh₀)
    have hconj_eq : ambMul slot (ambMul slot h₀ u) (ambInv slot h₀) =
        ⟨fun _ => 1, 1, fun k => (2 : F) • uAb k, fun ν => (4 : F) * uTor ν⟩ := by
      simp only [ambMul, ambInv, ambWeightDilation, h₀, u, hinv2I, AmbElem.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i; simp [smul_smul]
      · field_simp [h4ne]
      · funext k
        simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.mul_one, smul_smul]
        rw [inv_mul_cancel₀ h2ne, one_smul]
        abel
      · funext ν
        have : w₀ ν + 4 * uTor ν + 4 * 1 * -(4⁻¹ * w₀ ν) = 4 * uTor ν := by
          field_simp [h4ne]; ring
        exact this
    rw [hconj_eq] at hconj_mem
    have hneg2 : (⟨fun _ => 1, 1, fun k => (-2 : F) • uAb k, fun ν => (-2 : F) * uTor ν⟩ :
        AmbElem F N bTot r) ∈ H := hUScale (-2) uAb uTor hu
    have hprod := hMul _ hconj_mem _ hneg2
    have hprod_eq : ambMul slot
        ⟨fun _ => 1, 1, fun k => (2 : F) • uAb k, fun ν => (4 : F) * uTor ν⟩
        ⟨fun _ => 1, 1, fun k => (-2 : F) • uAb k, fun ν => (-2 : F) * uTor ν⟩ =
        ⟨fun _ => 1, 1, 0, fun ν => (2 : F) * uTor ν⟩ := by
      simp only [ambMul, Matrix.one_mulVec, one_mul, mul_one, AmbElem.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · funext k; simp
      · funext ν; ring
    rw [hprod_eq] at hprod
    have htor_mem : (⟨fun _ => 1, 1, 0, uTor⟩ : AmbElem F N bTot r) ∈ H := by
      have hs := hUScale ((2 : F)⁻¹) 0 (fun ν => (2 : F) * uTor ν) hprod
      convert hs using 1
      simp only [AmbElem.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · funext k; simp
      · funext ν; field_simp [h2ne]
    have hneg_tor : (⟨fun _ => 1, 1, 0, fun ν => (-1 : F) * uTor ν⟩ : AmbElem F N bTot r) ∈ H := by
      have hs := hUScale (-1) 0 uTor htor_mem
      convert hs using 1
      simp only [AmbElem.mk.injEq, true_and]
      refine ⟨?_, trivial⟩
      funext k; simp
    have hab_mem : (⟨fun _ => 1, 1, uAb, 0⟩ : AmbElem F N bTot r) ∈ H := by
      have hp := hMul _ hu _ hneg_tor
      convert hp using 1
      simp only [ambMul, Matrix.one_mulVec, one_mul, mul_one, AmbElem.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · funext k; simp
      · funext ν; change 0 = uTor ν + (-1) * uTor ν; ring
    exact ⟨hab_mem, htor_mem⟩
  refine ⟨hSplit, ?_⟩
  intro h hh
  let h₀ := ambWeightDilation (N := N) v₀ w₀
  have hcomm_mem : ambMul slot (ambMul slot h₀ h) (ambInv slot (ambMul slot h h₀)) ∈ H :=
    hMul _ (hMul _ hh₀ _ hh) _ (hInv _ (hMul _ hh _ hh₀))
  have hcomm_eq : ambMul slot (ambMul slot h₀ h) (ambInv slot (ambMul slot h h₀)) =
      ⟨fun _ => 1, 1,
        fun k => h.bAb k - Matrix.mulVec (h.a (slot k) - 1) (v₀ k),
        fun ν => 3 * h.bTor ν - (h.t - 1) * w₀ ν⟩ := by
    have hAh : ∀ i, IsUnit (h.a i) := hInvA h hh
    have hTh : h.t ≠ 0 := hInvT h hh
    have h2a_eq : ∀ i, (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) * h.a i =
        h.a i * ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F)) := fun i => by simp
    have h2a_unit : ∀ i, IsUnit (h.a i * ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F))) := fun i => by
      rw [← h2a_eq i]
      exact (hInvA _ hh₀ i).mul (hAh i)
    simp only [ambMul, ambInv, ambWeightDilation, h₀, AmbElem.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      rw [h2a_eq i]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (h2a_unit i))
    · have : (4 : F) * h.t = h.t * 4 := mul_comm _ _
      rw [this]
      exact mul_inv_cancel₀ (mul_ne_zero hTh h4ne)
    · funext k
      rw [h2a_eq (slot k)]
      have hmul := Matrix.mul_nonsing_inv (h.a (slot k) * ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F)))
        (Matrix.isUnit_iff_isUnit_det _ |>.mp (h2a_unit (slot k)))
      simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec]
      ext j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · funext ν
      have : (4 : F) * h.t * -((h.t * 4)⁻¹ * (h.bTor ν + h.t * w₀ ν)) =
          -(h.bTor ν + h.t * w₀ ν) := by
        field_simp [hTh, h4ne]
      rw [this]
      ring
  rw [hcomm_eq] at hcomm_mem
  have ⟨hab, htor3⟩ := hSplit _ _ hcomm_mem
  refine ⟨hab, ?_⟩
  have htor := hUScale ((3 : F)⁻¹) 0 (fun ν => 3 * h.bTor ν - (h.t - 1) * w₀ ν) htor3
  convert htor using 1
  simp only [AmbElem.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext k; simp
  · funext ν; field_simp [h3ne]

/-! ## Lemma 3.6: Spurious-branch cancellation algebra -/

theorem lem_3_6_spurious_branch_proved
    {K : Type*} [Field K] {m : ℕ}
    (B C : Fin m → K) (e : Fin m → ℕ) (he : ∀ ξ, 0 < e ξ)
    (ξ₀ : Fin m) (hC₀ : C ξ₀ ≠ 0) :
    let F : Polynomial (Polynomial K) :=
      ∏ ξ : Fin m, (Polynomial.X + Polynomial.C (Polynomial.C (C ξ) * Polynomial.X - Polynomial.C (B ξ))) ^ e ξ
    let kMin : ℕ := ∑ ξ ∈ Finset.univ.filter (fun ξ => C ξ = 0 ∧ B ξ = 0), e ξ
    F.coeff kMin ≠ 0 ∧
    (∀ k < kMin, F.coeff k = 0) ∧
    Polynomial.eval (B ξ₀ / C ξ₀) (F.coeff kMin) = 0 := by
  intro F kMin
  let P : Fin m → Polynomial K := fun ξ => Polynomial.C (C ξ) * Polynomial.X - Polynomial.C (B ξ)
  let S0 : Finset (Fin m) := Finset.univ.filter (fun ξ => C ξ = 0 ∧ B ξ = 0)
  let S1 : Finset (Fin m) := Finset.univ.filter (fun ξ => ¬ (C ξ = 0 ∧ B ξ = 0))
  have hP0 : ∀ ξ ∈ S0, P ξ = 0 := by
    intro ξ hξ
    have ⟨hC, hB⟩ := (Finset.mem_filter.mp hξ).2
    simp [P, hC, hB]
  have hP1 : ∀ ξ ∈ S1, P ξ ≠ 0 := by
    intro ξ hξ hzero
    have hnot := (Finset.mem_filter.mp hξ).2
    have hc1 := congr_arg (fun q => Polynomial.coeff q 1) hzero
    have hc0 := congr_arg (fun q => Polynomial.coeff q 0) hzero
    simp [P, Polynomial.coeff_X] at hc1 hc0
    exact hnot ⟨hc1, hc0⟩
  let G : Polynomial (Polynomial K) := ∏ ξ ∈ S1, (Polynomial.X + Polynomial.C (P ξ)) ^ e ξ
  have hF_eq : F = Polynomial.X ^ kMin * G := by
    change (∏ ξ ∈ Finset.univ, (Polynomial.X + Polynomial.C (P ξ)) ^ e ξ) =
      Polynomial.X ^ (∑ ξ ∈ S0, e ξ) * ∏ ξ ∈ S1, (Polynomial.X + Polynomial.C (P ξ)) ^ e ξ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ξ => C ξ = 0 ∧ B ξ = 0)]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun ξ hξ => ?_
    simp [hP0 ξ hξ]
  have hG0 : G.coeff 0 = ∏ ξ ∈ S1, (P ξ) ^ e ξ := by
    simp only [G, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
  have hF_coeff_min : F.coeff kMin = ∏ ξ ∈ S1, (P ξ) ^ e ξ := by
    rw [hF_eq, Polynomial.coeff_X_pow_mul']
    simp [hG0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hF_coeff_min]
    exact Finset.prod_ne_zero_iff.mpr fun ξ hξ => pow_ne_zero (e ξ) (hP1 ξ hξ)
  · intro k hk
    rw [hF_eq, Polynomial.coeff_X_pow_mul']
    simp [not_le_of_gt hk]
  · rw [hF_coeff_min, Polynomial.eval_prod]
    have hξ₀_mem : ξ₀ ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hC₀ h.1⟩
    refine Finset.prod_eq_zero hξ₀_mem ?_
    rw [Polynomial.eval_pow]
    have heval : Polynomial.eval (B ξ₀ / C ξ₀) (P ξ₀) = 0 := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel₀ _ hC₀, sub_self]
    rw [heval, zero_pow (Nat.ne_of_gt (he ξ₀))]

/-! ## Lemma 4.3: Rank tally and uniform Hilbert bound -/

theorem lem_4_3_rank_tally_proved
    (N_ell m' c' b_tot r u_ab u_tor : ℕ)
    (hmc : m' + c' ≤ N_ell) (hab : u_ab ≤ 2 * b_tot) (htor : u_tor ≤ r) :
    4 * (N_ell - m' - c') + 2 * c' + (m' + c') + (2 * b_tot - u_ab) + (r - u_tor) +
      (3 * m' + c' + 1 + u_ab + u_tor) =
    4 * N_ell + 1 + 2 * b_tot + r := by
  omega

private lemma descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) :
    ∀ k : ℕ, a.descFactorial k ≤ b.descFactorial k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) ih

theorem lem_4_3_hilbert_bound_proved (d h d_amb : ℕ) (hh : h ≤ d_amb) :
    (d : ℝ) ^ h / (Nat.factorial d_amb : ℝ) ≤ (d : ℝ) ^ h / (Nat.factorial h : ℝ) ∧
    (d : ℝ) ^ h / (Nat.factorial h : ℝ) ≤ (Nat.choose (d + h) h : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial h : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have hfac_le : (Nat.factorial h : ℝ) ≤ (Nat.factorial d_amb : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hh)
  refine ⟨div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le, ?_⟩
  rw [div_le_iff₀ hfac_pos]
  have hnat : d ^ h ≤ Nat.choose (d + h) h * Nat.factorial h := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    clear hh hfac_pos hfac_le
    induction h with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ]
      have h1 : d ≤ d + (k + 1) - k := by omega
      have h2 : (d + k).descFactorial k ≤ (d + (k + 1)).descFactorial k :=
        descFactorial_mono_left (by omega) k
      calc d ^ k * d
          ≤ (d + k).descFactorial k * (d + (k + 1) - k) := Nat.mul_le_mul ih h1
        _ ≤ (d + (k + 1)).descFactorial k * (d + (k + 1) - k) := Nat.mul_le_mul_right _ h2
        _ = (d + (k + 1) - k) * (d + (k + 1)).descFactorial k := Nat.mul_comm _ _
  exact_mod_cast hnat

/-! ## Theorem 4.6: Contact-vs-Hilbert contradiction arithmetic -/

theorem thm_4_6_transfer_contradiction_proved
    (η₀ C₀ C₁ : ℝ) (_hη : 0 < η₀) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (d_amb : ℕ) :
    ∃ (L₀ d : ℕ), 1 ≤ L₀ ∧ 2 ≤ d ∧
      ∀ (h : ℕ), 1 ≤ h → h ≤ d_amb →
      ∀ (q_k hF : ℝ), C₀ * (d : ℝ) ^ h ≤ q_k →
        ((L₀ * d : ℕ) : ℝ) * q_k - C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) ≤ hF →
        ((3 - η₀) / η₀) * (d : ℝ) < hF / q_k := by
  let L₀ : ℕ := Nat.ceil ((3 - η₀) / η₀) + 1
  have hL₀_ge1 : 1 ≤ L₀ := Nat.le_add_left 1 _
  have hL₀_gt : (3 - η₀) / η₀ < (L₀ : ℝ) := by
    have h1 : (3 - η₀) / η₀ ≤ (Nat.ceil ((3 - η₀) / η₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((3 - η₀) / η₀) : ℝ) + 1 = (L₀ : ℝ) := by simp [L₀]
    linarith
  set δ : ℝ := (L₀ : ℝ) - (3 - η₀) / η₀
  have hδ : 0 < δ := sub_pos.mpr hL₀_gt
  let d : ℕ := max 2 (Nat.ceil ((C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ) + 1)
  have hd_ge2 : 2 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_gt : (C₁ / C₀) * (L₀ : ℝ) ^ d_amb < δ * (d : ℝ) := by
    have h1 : (C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ < (d : ℝ) := by
      have hc : (C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ ≤
          (Nat.ceil ((C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ) : ℝ) := Nat.le_ceil _
      have hm : (Nat.ceil ((C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ) + 1 : ℕ) ≤ d := le_max_right _ _
      have hm' : (Nat.ceil ((C₁ / C₀) * (L₀ : ℝ) ^ d_amb / δ) : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast hm
      linarith
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp h1
  refine ⟨L₀, d, hL₀_ge1, hd_ge2, ?_⟩
  intro h hh1 hhd q_k hF hq hhF
  have hq_pos : 0 < q_k := lt_of_lt_of_le (mul_pos hC₀ (pow_pos hd_pos h)) hq
  have hsum_le : ∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1) ≤ ((L₀ * d : ℕ) : ℝ) ^ h := by
    have hterm : ∀ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1) ≤ ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by
      intro j hj
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) (h - 1)
    calc ∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)
        ≤ ∑ _j ∈ Finset.Icc 1 (L₀ * d), ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (L₀ * d)).card : ℝ) * ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by simp
      _ = ((L₀ * d : ℕ) : ℝ) * ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by simp [Nat.card_Icc]
      _ = ((L₀ * d : ℕ) : ℝ) ^ h := by rw [← pow_succ', Nat.sub_add_cancel hh1]
  have hL_pow_le : (L₀ : ℝ) ^ h ≤ (L₀ : ℝ) ^ d_amb :=
    pow_le_pow_right₀ (by exact_mod_cast hL₀_ge1 : (1 : ℝ) ≤ (L₀ : ℝ)) hhd
  have hratio : C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) / q_k ≤
      (C₁ / C₀) * (L₀ : ℝ) ^ d_amb := by
    have h1 : C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) ≤
        C₁ * ((L₀ : ℝ) ^ h * (d : ℝ) ^ h) := by
      have : ((L₀ * d : ℕ) : ℝ) ^ h = (L₀ : ℝ) ^ h * (d : ℝ) ^ h := by
        rw [Nat.cast_mul, mul_pow]
      rw [← this]
      exact mul_le_mul_of_nonneg_left hsum_le hC₁
    have h2 : C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) / q_k ≤
        C₁ * ((L₀ : ℝ) ^ h * (d : ℝ) ^ h) / (C₀ * (d : ℝ) ^ h) := by
      exact (div_le_div_of_nonneg_right h1 (le_of_lt hq_pos)).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hC₀ (pow_pos hd_pos h)) hq)
    have h3 : C₁ * ((L₀ : ℝ) ^ h * (d : ℝ) ^ h) / (C₀ * (d : ℝ) ^ h) =
        (C₁ / C₀) * (L₀ : ℝ) ^ h := by
      have hd_pow_ne : (d : ℝ) ^ h ≠ 0 := pow_ne_zero h (ne_of_gt hd_pos)
      field_simp [ne_of_gt hC₀, hd_pow_ne]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hL_pow_le (div_nonneg hC₁ (le_of_lt hC₀)))
  have hdiv : ((L₀ * d : ℕ) : ℝ) - C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) / q_k ≤
      hF / q_k := by
    rw [le_div_iff₀ hq_pos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hq_pos)]
    exact hhF
  have hcast : ((L₀ * d : ℕ) : ℝ) = (L₀ : ℝ) * (d : ℝ) := Nat.cast_mul L₀ d
  rw [hcast] at hdiv
  have hstep : ((3 - η₀) / η₀) * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (C₁ / C₀) * (L₀ : ℝ) ^ d_amb := by
    have : (L₀ : ℝ) * (d : ℝ) - ((3 - η₀) / η₀) * (d : ℝ) = δ * (d : ℝ) := by
      simp [δ]; ring
    linarith
  linarith

/-! ## Theorems 5.7 and 1.7: Abstract multi-factor and split-path peeling recurrences -/

theorem thm_5_7_induction_proved
    {α : Type*} (isAlgMod : α → Prop)
    (c r : ℕ)
    (rank : ∀ {m : ℕ}, (Fin m → α) → ℕ)
    (hBase : ∀ {m : ℕ} (lams : Fin m → α), (∀ i, isAlgMod (lams i)) →
      rank lams = 3 * m + c + 1 + r)
    (hPeel : ∀ {m : ℕ} (lams : Fin m → α), (∃ i, ¬ isAlgMod (lams i)) →
      ∃ (k : ℕ) (m' : ℕ) (lams' : Fin m' → α),
        1 ≤ k ∧ m' + k = m ∧ rank lams = 3 * k + rank lams')
    {m : ℕ} (lams : Fin m → α) :
    rank lams = 3 * m + c + 1 + r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hall : ∀ i, isAlgMod (lams i)
    · exact hBase lams hall
    · push Not at hall
      rcases hPeel lams hall with ⟨k, m', lams', hk, hmk, hrank⟩
      have hm'lt : m' < m := by omega
      have hrec := ih m' hm'lt lams'
      omega

theorem thm_1_7_split_induction_proved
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
    rank lams bTot r = 3 * m + c + 1 + 2 * bTot + r := by
  induction m using Nat.strong_induction_on generalizing bTot r with
  | h m ih =>
    by_cases hall : ∀ i, isAlgMod (lams i)
    · suffices ∀ N bTot' r', bTot' + r' = N →
          rank lams bTot' r' = 3 * m + c + 1 + 2 * bTot' + r' from
        this (bTot + r) bTot r rfl
      intro N
      induction N using Nat.strong_induction_on with
      | h N ihN =>
        intro bTot' r' hsum
        exact hFixedBase lams bTot' r' hall fun b'' r'' hlt =>
          ihN (b'' + r'') (by omega) b'' r'' rfl
    · push Not at hall
      rcases hVarPeel lams bTot r hall with ⟨k, m', bVar, bRem, lams', hk, hmk, hb, hrank⟩
      have hm'lt : m' < m := by omega
      have hrec := ih m' hm'lt lams' bRem r
      omega

/-! ## Theorem 1.1: Deriving Joint Multi-Point Modular--Exponential Schanuel from `Main1PaperEngine` -/

private lemma exp_int_mul_theta (m : ℤ) : Complex.exp ((m : ℂ) * theta) = 1 := by
  unfold theta
  simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I m

private lemma exists_toric_basis {n s : ℕ} (τ : Fin n → ℂ) (z : Fin s → ℂ) :
    let r := toricRank τ z
    ∃ (v : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (1 : ℂ) v) ∧
      ∀ ν : Fin r, v ν ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τ ∪ Set.range (fun k => z k / theta))) := by
  let S : Set ℂ := insert (1 : ℂ) (Set.range τ ∪ Set.range (fun k => z k / theta))
  let V : Submodule ℚ ℂ := Submodule.span ℚ S
  have hSfin : S.Finite :=
    ((Set.finite_range τ).union (Set.finite_range _)).insert 1
  have _ : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ hSfin
  have h1V : (1 : ℂ) ∈ V := Submodule.subset_span (Set.mem_insert 1 _)
  let L1 : Submodule ℚ V := Submodule.span ℚ ({(⟨1, h1V⟩ : V)} : Set V)
  have hL1_dim : Module.finrank ℚ L1 = 1 := by
    rw [finrank_span_singleton]
    intro h
    have : (1 : ℂ) = 0 := congr_arg Subtype.val h
    exact one_ne_zero this
  have hquot_dim : Module.finrank ℚ (V ⧸ L1) = toricRank τ z := by
    have hadd := Submodule.finrank_quotient_add_finrank L1
    rw [hL1_dim] at hadd
    unfold toricRank
    change Module.finrank ℚ (V ⧸ L1) = Module.finrank ℚ V - 1
    omega
  let b := Module.finBasis ℚ (V ⧸ L1)
  let b' : Module.Basis (Fin (toricRank τ z)) ℚ (V ⧸ L1) :=
    b.reindex (finCongr hquot_dim)
  have hlift : ∀ ν : Fin (toricRank τ z), ∃ u : V, L1.mkQ u = b' ν :=
    fun ν => Submodule.mkQ_surjective L1 (b' ν)
  choose u hu using hlift
  refine ⟨fun ν => (u ν : ℂ), ?_, fun ν => (u ν).2⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsumV : (g 0) • (⟨1, h1V⟩ : V) + ∑ ν : Fin (toricRank τ z), g ν.succ • u ν = 0 := by
    apply Subtype.ext
    simpa [Fin.sum_univ_succ] using hg
  have hquot0 : ∑ ν : Fin (toricRank τ z), g ν.succ • b' ν = 0 := by
    have hmk := congr_arg L1.mkQ hsumV
    rw [map_add, map_sum, map_smul, map_zero] at hmk
    have h0 : L1.mkQ (⟨1, h1V⟩ : V) = 0 :=
      (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero L1).mpr (Submodule.subset_span rfl))
    rw [h0, smul_zero, zero_add] at hmk
    simpa [map_smul, hu] using hmk
  have hg_succ : ∀ ν : Fin (toricRank τ z), g ν.succ = 0 :=
    Fintype.linearIndependent_iff.mp b'.linearIndependent (fun ν => g ν.succ) hquot0
  have hg0 : g 0 = 0 := by
    simp only [hg_succ, zero_smul, Finset.sum_const_zero, add_zero] at hsumV
    have h1 : (g 0 : ℂ) = 0 := by
      have := congr_arg Subtype.val hsumV
      simpa using this
    exact Rat.cast_injective (α := ℂ) (by simpa using h1)
  intro i
  exact Fin.cases hg0 hg_succ i

private lemma rat_span_repr {n s : ℕ} (τ : Fin n → ℂ) (z : Fin s → ℂ) {v : ℂ}
    (hv : v ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τ ∪ Set.range (fun k => z k / theta)))) :
    ∃ (c₀ : ℚ) (a : Fin n → ℚ) (b : Fin s → ℚ),
      v = (c₀ : ℂ) + (∑ i : Fin n, (a i : ℂ) * τ i) +
          (∑ k : Fin s, (b k : ℂ) * (z k / theta)) := by
  let P : ℂ → Prop := fun w =>
    ∃ (c₀ : ℚ) (a : Fin n → ℚ) (b : Fin s → ℚ),
      w = (c₀ : ℂ) + (∑ i : Fin n, (a i : ℂ) * τ i) +
          (∑ k : Fin s, (b k : ℂ) * (z k / theta))
  refine Submodule.span_induction (p := fun w _ => P w) ?_ ?_ ?_ ?_ hv
  · intro x hx
    rcases hx with rfl | (⟨i, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨1, 0, 0, by simp⟩
    · refine ⟨0, Pi.single i 1, 0, ?_⟩
      simp [Pi.single_apply, apply_ite (fun q : ℚ => (q : ℂ)), ite_mul, Finset.sum_ite_eq']
    · refine ⟨0, 0, Pi.single k 1, ?_⟩
      simp [Pi.single_apply, apply_ite (fun q : ℚ => (q : ℂ)), ite_mul, Finset.sum_ite_eq']
  · exact ⟨0, 0, 0, by simp⟩
  · rintro x y _ _ ⟨c1, a1, b1, rfl⟩ ⟨c2, a2, b2, rfl⟩
    refine ⟨c1 + c2, a1 + a2, b1 + b2, ?_⟩
    simp only [Rat.cast_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · rintro q x _ ⟨c1, a1, b1, rfl⟩
    refine ⟨q * c1, fun i => q * a1 i, fun k => q * b1 k, ?_⟩
    rw [Rat.smul_def, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [Rat.cast_mul, mul_assoc]

theorem thm_1_1_main1_proved (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n s : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) (z : Fin s → ℂ) :
    ((3 * countNonCMOrbits τ + countCMFields τ + 1 + toricRank τ z : ℕ) : Cardinal) ≤
      trdegQbar (main1GenSet M.E2 M.E4 M.E6 τ z) := by
  rcases exists_toric_basis τ z with ⟨v, hv_indep, hv_span⟩
  let ζ : Fin (toricRank τ z) → ℂ := fun ν => theta * v ν
  have hζ_indep : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν => ζ ν / theta)) := by
    have : (fun ν => ζ ν / theta) = v := by
      funext ν; simp [ζ, mul_div_cancel_left₀ _ theta_ne_zero]
    rwa [this]
  have hbound := E.full_rank_trdeg τ ζ hτ hζ_indep
  refine hbound.trans (trdegQbar_le_of_isAlg ?_)
  set Smain := main1GenSet M.E2 M.E4 M.E6 τ z
  have hpi : IsAlgOverQbar Smain (Real.pi : ℂ) := isAlgOverQbar_of_mem_set (by simp [Smain, main1GenSet])
  have hθm : IsAlgOverQbar Smain theta := by
    unfold theta
    exact ((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 2)).mul hpi).mul
      (isAlgOverQbar_of_mem_Qbar I_mem_Qbar)
  have hτ_mem : ∀ i, IsAlgOverQbar Smain (τ i) := fun i =>
    isAlgOverQbar_of_mem_set (by right; left; exact mem_iUnion.mpr ⟨i, by simp⟩)
  have hq_mem : ∀ i, IsAlgOverQbar Smain (qNome (τ i)) := fun i =>
    isAlgOverQbar_of_mem_set (by right; left; exact mem_iUnion.mpr ⟨i, by simp⟩)
  have hz_mem : ∀ k, IsAlgOverQbar Smain (z k) := fun k =>
    isAlgOverQbar_of_mem_set (by right; right; exact mem_iUnion.mpr ⟨k, by simp⟩)
  have hexpz_mem : ∀ k, IsAlgOverQbar Smain (Complex.exp (z k)) := fun k =>
    isAlgOverQbar_of_mem_set (by right; right; exact mem_iUnion.mpr ⟨k, by simp⟩)
  intro x hx
  rcases hx with rfl | (hx1 | hx2)
  · exact hpi
  · rcases mem_iUnion.mp hx1 with ⟨i, hi⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact hτ_mem i
    · exact isAlgOverQbar_of_mem_set (by right; left; exact mem_iUnion.mpr ⟨i, by simp⟩)
    · exact isAlgOverQbar_of_mem_set (by right; left; exact mem_iUnion.mpr ⟨i, by simp⟩)
    · exact isAlgOverQbar_of_mem_set (by right; left; exact mem_iUnion.mpr ⟨i, by simp⟩)
  · rcases mem_iUnion.mp hx2 with ⟨ν, hν⟩
    rcases rat_span_repr τ z (hv_span ν) with ⟨c₀, a, b, hv_eq⟩
    have hζ_eq : ζ ν = (c₀ : ℂ) * theta + (∑ i : Fin n, (a i : ℂ) * (theta * τ i)) +
        (∑ k : Fin s, (b k : ℂ) * z k) := by
      simp only [ζ, hv_eq, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by
          have : theta * ((b k : ℂ) * (z k / theta)) = (b k : ℂ) * z k := by
            field_simp [theta_ne_zero]
          exact this
    rcases hν with rfl | rfl
    · rw [hζ_eq]
      refine ((isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar c₀)).mul hθm |>.add ?_).add ?_
      · exact alg_sum Finset.univ _ fun i _ =>
          (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (a i))).mul (hθm.mul (hτ_mem i))
      · exact alg_sum Finset.univ _ fun k _ =>
          (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (b k))).mul (hz_mem k)
    · let D : ℕ := c₀.den * (∏ i : Fin n, (a i).den) * (∏ k : Fin s, (b k).den)
      have hD_pos : 0 < D := by
        refine mul_pos (mul_pos c₀.den_pos ?_) ?_
        · exact Finset.prod_pos fun i _ => (a i).den_pos
        · exact Finset.prod_pos fun k _ => (b k).den_pos
      have hDc₀ : ∃ m₀ : ℤ, (D : ℚ) * c₀ = m₀ := by
        refine ⟨c₀.num * ((∏ i : Fin n, (a i).den) * (∏ k : Fin s, (b k).den) : ℕ), ?_⟩
        have hc : c₀ * (c₀.den : ℚ) = c₀.num := Rat.mul_den_eq_num c₀
        simp only [D, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        calc (c₀.den : ℚ) * ((∏ i : Fin n, (a i).den : ℕ) : ℚ) * ((∏ k : Fin s, (b k).den : ℕ) : ℚ) * c₀
            = (c₀ * (c₀.den : ℚ)) * (((∏ i : Fin n, (a i).den : ℕ) : ℚ) * ((∏ k : Fin s, (b k).den : ℕ) : ℚ)) := by ring
          _ = (c₀.num : ℚ) * (((∏ i : Fin n, (a i).den : ℕ) : ℚ) * ((∏ k : Fin s, (b k).den : ℕ) : ℚ)) := by rw [hc]
          _ = _ := by push_cast; ring
      have hDa : ∀ i : Fin n, ∃ ai : ℤ, (D : ℚ) * a i = ai := fun i => by
        have hdvd : (a i).den ∣ D := dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(a i).num * (q : ℤ), ?_⟩
        rw [hq, Nat.cast_mul]
        have ha : a i * ((a i).den : ℚ) = (a i).num := Rat.mul_den_eq_num (a i)
        calc ((a i).den : ℚ) * (q : ℚ) * a i = (a i * ((a i).den : ℚ)) * (q : ℚ) := by ring
          _ = ((a i).num : ℚ) * (q : ℚ) := by rw [ha]
          _ = _ := by push_cast; ring
      have hDb : ∀ k : Fin s, ∃ bk : ℤ, (D : ℚ) * b k = bk := fun k => by
        have hdvd : (b k).den ∣ D :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(b k).num * (q : ℤ), ?_⟩
        rw [hq, Nat.cast_mul]
        have hb : b k * ((b k).den : ℚ) = (b k).num := Rat.mul_den_eq_num (b k)
        calc ((b k).den : ℚ) * (q : ℚ) * b k = (b k * ((b k).den : ℚ)) * (q : ℚ) := by ring
          _ = ((b k).num : ℚ) * (q : ℚ) := by rw [hb]
          _ = _ := by push_cast; ring
      rcases hDc₀ with ⟨m₀, hm₀⟩
      choose ai hai using hDa
      choose bk hbk using hDb
      have hDζ : (D : ℂ) * ζ ν = (m₀ : ℂ) * theta +
          (∑ i : Fin n, (ai i : ℂ) * (theta * τ i)) +
          (∑ k : Fin s, (bk k : ℂ) * z k) := by
        rw [hζ_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          · rw [← mul_assoc]; congr 1; exact_mod_cast hm₀
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc]; congr 1; exact_mod_cast hai i
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc]; congr 1; exact_mod_cast hbk k
      have hpow : (Complex.exp (ζ ν)) ^ D =
          (∏ i : Fin n, (qNome (τ i)) ^ (ai i)) * (∏ k : Fin s, (Complex.exp (z k)) ^ (bk k)) := by
        rw [← Complex.exp_nat_mul, hDζ, Complex.exp_add, Complex.exp_add,
          exp_int_mul_theta m₀, one_mul, Complex.exp_sum, Complex.exp_sum]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [qNome, ← Complex.exp_int_mul]
        · refine Finset.prod_congr rfl fun k _ => ?_
          rw [← Complex.exp_int_mul]
      refine isAlgOverQbar_of_pow_eq (n := D) (Nat.ne_of_gt hD_pos) hpow ?_
      exact (alg_prod Finset.univ _ fun i _ => alg_zpow (hq_mem i) (ai i)).mul
        (alg_prod Finset.univ _ fun k _ => alg_zpow (hexpz_mem k) (bk k))

end ModularSchanuel.Proofs
