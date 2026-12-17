/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Algebraic and Number-Theoretic Core for Bertrand's Conjecture 3.25 (Theorem 1.3(c))

1. Upper half-plane criterion `InH (w / theta)` from `exp w = q` and `0 < ‖q‖ < 1`.
2. Extraction of unique coprime `(a, b)`, exact root-of-unity order `e ≥ 1`, and primitive
   `2 × 2` integer matrix `g₀ = [[ea, -k], [0, eb]]` of determinant `e² a b`.
3. Bivariate UFD proportionality `P = C κ * Q` over `Qbar` when `P, Q` are irreducible
   and share a common zero `(x, y)` with `x` transcendental over `Qbar`.
4. Rational descent: if `Pq ∈ ℚ[X, Y]` is irreducible over `ℚ` alone and vanishes at `(x, y)`
   where `Q_int ∈ ℤ[X, Y]` is irreducible over `Qbar` and vanishes at `(x, y)` with `x`
   transcendental over `Qbar`, then `Pq = C κq * Q_int` with `κq ∈ ℚˣ`.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Proofs

open ModularSchanuel

/-! ## Part 1: Logarithms of nomes lie in the upper half-plane -/

lemma inH_of_exp_norm_lt_one {q w : ℂ} (hqLt : ‖q‖ < 1) (hw : Complex.exp w = q) :
    InH (w / theta) := by
  unfold InH theta
  have hnorm : Real.exp w.re = ‖q‖ := by
    rw [← hw, Complex.norm_exp]
  have hwre : w.re < 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ Real.exp w.re := Real.one_le_exp h
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have him : (w / (2 * (Real.pi : ℂ) * Complex.I)).im = -w.re / (2 * Real.pi) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, div_mul_eq_div_div, Complex.div_I]
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.div_ofReal_re]
    ring
  rw [him]
  exact div_pos (neg_pos.mpr hwre) (by positivity)

/-! ## Part 2: Primitive level `s = e² a b` for multiplicatively dependent algebraic nomes -/

lemma norm_eq_one_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ n = 1 := by
    rw [← norm_pow, hz, norm_one]
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt h0 (Nat.ne_of_gt hn)
    simp at this
    linarith
  · exact heq
  · have : (1 : ℝ) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hn)
    simp at this
    linarith

lemma bertrand_coprime_primitive_level {q₁ q₂ : ℂ}
    (hq₁Pos : 0 < ‖q₁‖) (hq₁Lt : ‖q₁‖ < 1)
    (hq₂Pos : 0 < ‖q₂‖) (hq₂Lt : ‖q₂‖ < 1)
    (hDep : ¬ MultIndepPair q₁ q₂) :
    ∃ (a b e : ℕ) (k : ℤ) (τ₁ τ₂ : ℂ),
      0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ 0 < e ∧
      (∀ a' b' : ℕ, 0 < a' → 0 < b' → Nat.Coprime a' b' →
        (∃ n : ℕ, 0 < n ∧ (q₁ ^ a' / q₂ ^ b') ^ n = 1) → a' = a ∧ b' = b) ∧
      (q₁ ^ a / q₂ ^ b) ^ e = 1 ∧
      (∀ d : ℕ, 0 < d → (q₁ ^ a / q₂ ^ b) ^ d = 1 → e ∣ d) ∧
      InH τ₁ ∧ InH τ₂ ∧ qNome τ₁ = q₁ ∧ qNome τ₂ = q₂ ∧
      let g0 : Matrix (Fin 2) (Fin 2) ℤ := ![![((e * a : ℕ) : ℤ), -k], ![0, ((e * b : ℕ) : ℤ)]]
      IsPrimitiveMat2 g0 ∧
      g0.det = ((e ^ 2 * a * b : ℕ) : ℤ) ∧
      τ₂ = mobiusActInt g0 τ₁ := by
  have hq₁Ne : q₁ ≠ 0 := norm_pos_iff.mp hq₁Pos
  have hq₂Ne : q₂ ≠ 0 := norm_pos_iff.mp hq₂Pos
  have hlog₁ : Real.log ‖q₁‖ < 0 := Real.log_neg hq₁Pos hq₁Lt
  have hlog₂ : Real.log ‖q₂‖ < 0 := Real.log_neg hq₂Pos hq₂Lt
  unfold MultIndepPair at hDep
  push Not at hDep
  rcases hDep with ⟨a', b', hrel, hne⟩
  have hnorm_rel : (a' : ℝ) * Real.log ‖q₁‖ + (b' : ℝ) * Real.log ‖q₂‖ = 0 := by
    have h1 : ‖q₁ ^ a' * q₂ ^ b'‖ = 1 := by rw [hrel, norm_one]
    rw [norm_mul, norm_zpow, norm_zpow] at h1
    have h2 := congr_arg Real.log h1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow] at h2
    exact h2
  have ha'ne : a' ≠ 0 := by
    intro ha0
    rw [ha0] at hnorm_rel
    simp only [Int.cast_zero, zero_mul, zero_add] at hnorm_rel
    have hb0 : (b' : ℝ) = 0 := (mul_eq_zero.mp hnorm_rel).resolve_right (ne_of_lt hlog₂)
    exact hne ha0 (Int.cast_eq_zero.mp hb0)
  have hb'ne : b' ≠ 0 := by
    intro hb0
    rw [hb0] at hnorm_rel
    simp only [Int.cast_zero, zero_mul, add_zero] at hnorm_rel
    have ha0 : (a' : ℝ) = 0 := (mul_eq_zero.mp hnorm_rel).resolve_right (ne_of_lt hlog₁)
    exact hne (Int.cast_eq_zero.mp ha0) hb0
  -- Ensure a₀ > 0 and b₀ > 0 with q₁^a₀ = q₂^b₀
  have hpos_rel : ∃ (a₀ b₀ : ℕ), 0 < a₀ ∧ 0 < b₀ ∧ q₁ ^ a₀ = q₂ ^ b₀ := by
    rcases lt_or_gt_of_ne ha'ne with ha_neg | ha_pos
    · have hb_pos : 0 < b' := by
        by_contra hb_le
        push Not at hb_le
        have h1 : (0 : ℝ) < (a' : ℝ) * Real.log ‖q₁‖ :=
          mul_pos_of_neg_of_neg (Int.cast_lt_zero.mpr ha_neg) hlog₁
        have h2 : (0 : ℝ) ≤ (b' : ℝ) * Real.log ‖q₂‖ :=
          mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hb_le) (le_of_lt hlog₂)
        linarith
      refine ⟨(-a').toNat, b'.toNat, by omega, by omega, ?_⟩
      have ha_eq : ((-a').toNat : ℤ) = -a' := Int.toNat_of_nonneg (by omega)
      have hb_eq : (b'.toNat : ℤ) = b' := Int.toNat_of_nonneg (by omega)
      have h1 : q₁ ^ (-a') = q₂ ^ b' := by
        rw [zpow_neg]
        calc (q₁ ^ a')⁻¹ = (q₁ ^ a')⁻¹ * (q₁ ^ a' * q₂ ^ b') := by rw [hrel, mul_one]
          _ = q₂ ^ b' := by
            rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero a' hq₁Ne), one_mul]
      rwa [← zpow_natCast, ← zpow_natCast, ha_eq, hb_eq]
    · have hb_neg : b' < 0 := by
        by_contra hb_ge
        push Not at hb_ge
        have h1 : (a' : ℝ) * Real.log ‖q₁‖ < 0 :=
          mul_neg_of_pos_of_neg (Int.cast_pos.mpr ha_pos) hlog₁
        have h2 : (b' : ℝ) * Real.log ‖q₂‖ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hb_ge) (le_of_lt hlog₂)
        linarith
      refine ⟨a'.toNat, (-b').toNat, by omega, by omega, ?_⟩
      have ha_eq : (a'.toNat : ℤ) = a' := Int.toNat_of_nonneg (by omega)
      have hb_eq : ((-b').toNat : ℤ) = -b' := Int.toNat_of_nonneg (by omega)
      have h1 : q₁ ^ a' = q₂ ^ (-b') := by
        rw [zpow_neg]
        calc q₁ ^ a' = (q₁ ^ a' * q₂ ^ b') * (q₂ ^ b')⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero b' hq₂Ne), mul_one]
          _ = (q₂ ^ b')⁻¹ := by rw [hrel, one_mul]
      rwa [← zpow_natCast, ← zpow_natCast, ha_eq, hb_eq]
  rcases hpos_rel with ⟨a₀, b₀, ha₀, hb₀, hpow₀⟩
  let g := Nat.gcd a₀ b₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₀ ha₀
  let a := a₀ / g
  let b := b₀ / g
  have ha_mul : a * g = a₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left a₀ b₀)
  have hb_mul : b * g = b₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right a₀ b₀)
  have ha_pos : 0 < a := by
    by_contra h; push Not at h
    have : a = 0 := Nat.eq_zero_of_le_zero h
    rw [this, zero_mul] at ha_mul; omega
  have hb_pos : 0 < b := by
    by_contra h; push Not at h
    have : b = 0 := Nat.eq_zero_of_le_zero h
    rw [this, zero_mul] at hb_mul; omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hξ_pow_g : (q₁ ^ a / q₂ ^ b) ^ g = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, ha_mul, hb_mul, hpow₀,
      div_self (pow_ne_zero b₀ hq₂Ne)]
  -- Uniqueness of (a, b)
  have hlog_ab : (a : ℝ) * Real.log ‖q₁‖ = (b : ℝ) * Real.log ‖q₂‖ := by
    have hn1 : ‖q₁ ^ a / q₂ ^ b‖ = 1 := norm_eq_one_of_pow_eq_one hg_pos hξ_pow_g
    rw [norm_div, norm_pow, norm_pow, div_eq_one_iff_eq (by positivity)] at hn1
    have h2 := congr_arg Real.log hn1
    rw [Real.log_pow, Real.log_pow] at h2
    exact h2
  have huniq : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Nat.Coprime a' b' →
      (∃ n : ℕ, 0 < n ∧ (q₁ ^ a' / q₂ ^ b') ^ n = 1) → a' = a ∧ b' = b := by
    intro a' b' ha' hb' hcop' ⟨n, hn, hpn⟩
    have hn1 : ‖q₁ ^ a' / q₂ ^ b'‖ = 1 := norm_eq_one_of_pow_eq_one hn hpn
    rw [norm_div, norm_pow, norm_pow, div_eq_one_iff_eq (by positivity)] at hn1
    have hlog' : (a' : ℝ) * Real.log ‖q₁‖ = (b' : ℝ) * Real.log ‖q₂‖ := by
      have h2 := congr_arg Real.log hn1
      rw [Real.log_pow, Real.log_pow] at h2
      exact h2
    have hcrossR : ((a' * b : ℕ) : ℝ) * Real.log ‖q₁‖ = ((a * b' : ℕ) : ℝ) * Real.log ‖q₁‖ := by
      push_cast
      calc (a' : ℝ) * (b : ℝ) * Real.log ‖q₁‖
          = (b : ℝ) * ((a' : ℝ) * Real.log ‖q₁‖) := by ring
        _ = (b : ℝ) * ((b' : ℝ) * Real.log ‖q₂‖) := by rw [hlog']
        _ = (b' : ℝ) * ((b : ℝ) * Real.log ‖q₂‖) := by ring
        _ = (b' : ℝ) * ((a : ℝ) * Real.log ‖q₁‖) := by rw [← hlog_ab]
        _ = (a : ℝ) * (b' : ℝ) * Real.log ‖q₁‖ := by ring
    have hcross : a' * b = a * b' := by
      have := mul_right_cancel₀ (ne_of_lt hlog₁) hcrossR
      exact_mod_cast this
    have hdvd1 : a' ∣ a := hcop'.dvd_of_dvd_mul_right ⟨b, by linarith⟩
    have hdvd2 : a ∣ a' := hcop.dvd_of_dvd_mul_right ⟨b', by linarith⟩
    have ha_eq : a' = a := Nat.dvd_antisymm hdvd1 hdvd2
    have hb_eq : b' = b := by
      rw [ha_eq] at hcross
      exact (mul_left_cancel₀ (Nat.ne_of_gt ha_pos) hcross).symm
    exact ⟨ha_eq, hb_eq⟩
  -- Exact order e ≥ 1
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (q₁ ^ a / q₂ ^ b) ^ n = 1 := ⟨g, hg_pos, hξ_pow_g⟩
  let e : ℕ := Nat.find hex
  have he_spec : 0 < e ∧ (q₁ ^ a / q₂ ^ b) ^ e = 1 := Nat.find_spec hex
  have he_pos : 0 < e := he_spec.1
  have he_pow : (q₁ ^ a / q₂ ^ b) ^ e = 1 := he_spec.2
  have he_min : ∀ d : ℕ, 0 < d → (q₁ ^ a / q₂ ^ b) ^ d = 1 → e ∣ d := by
    intro d hd hpd
    by_contra hndvd
    have hr_pos : 0 < d % e := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hr_lt : d % e < e := Nat.mod_lt d he_pos
    have hpr : (q₁ ^ a / q₂ ^ b) ^ (d % e) = 1 := by
      have hdiv : e * (d / e) + d % e = d := Nat.div_add_mod d e
      have h1 : ((q₁ ^ a / q₂ ^ b) ^ e) ^ (d / e) * (q₁ ^ a / q₂ ^ b) ^ (d % e) = 1 := by
        rw [← pow_mul, ← pow_add, hdiv, hpd]
      rw [he_pow, one_pow, one_mul] at h1
      exact h1
    exact Nat.find_min hex hr_lt ⟨hr_pos, hpr⟩
  -- Choose logarithms τ₁, τ₂ ∈ ℍ
  let τ₁ : ℂ := Complex.log q₁ / theta
  let τ₂ : ℂ := Complex.log q₂ / theta
  have hθ : theta ≠ 0 := by
    unfold theta
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hq₁_exp : Complex.exp (Complex.log q₁) = q₁ := Complex.exp_log hq₁Ne
  have hq₂_exp : Complex.exp (Complex.log q₂) = q₂ := Complex.exp_log hq₂Ne
  have hH₁ : InH τ₁ := inH_of_exp_norm_lt_one hq₁Lt hq₁_exp
  have hH₂ : InH τ₂ := inH_of_exp_norm_lt_one hq₂Lt hq₂_exp
  have hqN₁ : qNome τ₁ = q₁ := by
    unfold qNome
    rw [show theta * τ₁ = Complex.log q₁ from mul_div_cancel₀ _ hθ, hq₁_exp]
  have hqN₂ : qNome τ₂ = q₂ := by
    unfold qNome
    rw [show theta * τ₂ = Complex.log q₂ from mul_div_cancel₀ _ hθ, hq₂_exp]
  have hexp_eq : Complex.exp (theta * ((e : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂))) = 1 := by
    have harg : theta * ((e : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂)) =
        (e : ℂ) * ((a : ℂ) * (theta * τ₁) - (b : ℂ) * (theta * τ₂)) := by ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul]
    change (qNome τ₁ ^ a / qNome τ₂ ^ b) ^ e = 1
    rw [hqN₁, hqN₂, he_pow]
  rw [Complex.exp_eq_one_iff] at hexp_eq
  rcases hexp_eq with ⟨k, hk⟩
  have hlin : (e : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂) = (k : ℂ) := by
    have hk' : theta * ((e : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂)) = theta * (k : ℂ) := by
      unfold theta at hk ⊢
      linear_combination hk
    exact mul_left_cancel₀ hθ hk'
  -- gcd(k, e) = 1
  have hgcd_ke : Int.gcd k (e : ℤ) = 1 := by
    let d := Int.gcd k (e : ℤ)
    have hd_pos : 0 < d := by
      have : d ≠ 0 := by
        intro h0
        have := (Int.gcd_eq_zero_iff.mp h0).2
        omega
      omega
    have hd_dvd_e : d ∣ e := by
      have : (d : ℤ) ∣ (e : ℤ) := Int.gcd_dvd_right k (e : ℤ)
      exact_mod_cast this
    have hd_dvd_k : (d : ℤ) ∣ k := Int.gcd_dvd_left k (e : ℤ)
    rcases hd_dvd_e with ⟨e', he'⟩
    rcases hd_dvd_k with ⟨k', hk'⟩
    have he'_pos : 0 < e' := by
      by_contra h0; push Not at h0
      have : e' = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at he'; omega
    have hlin' : (e' : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂) = (k' : ℂ) := by
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      apply mul_left_cancel₀ hdC
      calc (d : ℂ) * ((e' : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂))
          = ((d * e' : ℕ) : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂) := by push_cast; ring
        _ = (e : ℂ) * ((a : ℂ) * τ₁ - (b : ℂ) * τ₂) := by rw [← he']
        _ = (k : ℂ) := hlin
        _ = (d : ℂ) * (k' : ℂ) := by rw [hk']; push_cast; ring
    have hpow_e' : (q₁ ^ a / q₂ ^ b) ^ e' = 1 := by
      rw [← hqN₁, ← hqN₂]
      change (Complex.exp (theta * τ₁) ^ a / Complex.exp (theta * τ₂) ^ b) ^ e' = 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_nat_mul]
      have harg : (e' : ℂ) * ((a : ℂ) * (theta * τ₁) - (b : ℂ) * (theta * τ₂)) =
          (k' : ℂ) * (2 * Real.pi * Complex.I) := by
        unfold theta
        have := congr_arg (theta * ·) hlin'
        unfold theta at this
        linear_combination this
      rw [harg]
      exact Complex.exp_eq_one_iff.mpr ⟨k', rfl⟩
    have he_dvd_e' : e ∣ e' := he_min e' he'_pos hpow_e'
    have hd_eq : d = 1 := by
      have hle : e ≤ e' := Nat.le_of_dvd he'_pos he_dvd_e'
      nlinarith
    exact hd_eq
  -- Primitive matrix g₀ = [[ea, -k], [0, eb]]
  let g0 : Matrix (Fin 2) (Fin 2) ℤ := ![![((e * a : ℕ) : ℤ), -k], ![0, ((e * b : ℕ) : ℤ)]]
  have hprim : IsPrimitiveMat2 g0 := by
    unfold IsPrimitiveMat2
    let gVal := Int.gcd ((e * a : ℕ) : ℤ) (Int.gcd (-k) (Int.gcd 0 ((e * b : ℕ) : ℤ)))
    change gVal = 1
    apply Nat.eq_one_of_dvd_one
    have h1 : gVal ∣ Nat.gcd (e * a) (e * b) := by
      apply Nat.dvd_gcd
      · have hd : (gVal : ℤ) ∣ ((e * a : ℕ) : ℤ) := Int.gcd_dvd_left _ _
        exact_mod_cast hd
      · have hd1 : (gVal : ℤ) ∣ (Int.gcd (-k) (Int.gcd 0 ((e * b : ℕ) : ℤ)) : ℤ) :=
          Int.gcd_dvd_right _ _
        have hd2 : (Int.gcd (-k) (Int.gcd 0 ((e * b : ℕ) : ℤ)) : ℤ) ∣
            (Int.gcd 0 ((e * b : ℕ) : ℤ) : ℤ) := Int.gcd_dvd_right _ _
        have hd3 : (Int.gcd 0 ((e * b : ℕ) : ℤ) : ℤ) ∣ ((e * b : ℕ) : ℤ) := Int.gcd_dvd_right _ _
        exact_mod_cast dvd_trans hd1 (dvd_trans hd2 hd3)
    have h2 : Nat.gcd (e * a) (e * b) = e := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    rw [h2] at h1
    have h3 : (gVal : ℤ) ∣ k := by
      have hd1 : (gVal : ℤ) ∣ (Int.gcd (-k) (Int.gcd 0 ((e * b : ℕ) : ℤ)) : ℤ) :=
          Int.gcd_dvd_right _ _
      have hd2 : (Int.gcd (-k) (Int.gcd 0 ((e * b : ℕ) : ℤ)) : ℤ) ∣ -k := Int.gcd_dvd_left _ _
      exact dvd_neg.mp (dvd_trans hd1 hd2)
    have h4 : gVal ∣ Int.gcd k (e : ℤ) := by
      have : (gVal : ℤ) ∣ (Int.gcd k (e : ℤ) : ℤ) := Int.dvd_coe_gcd h3 (by exact_mod_cast h1)
      exact_mod_cast this
    simpa [hgcd_ke] using h4
  have hdet : g0.det = ((e ^ 2 * a * b : ℕ) : ℤ) := by
    rw [Matrix.det_fin_two]
    simp only [g0, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hmob : τ₂ = mobiusActInt g0 τ₁ := by
    unfold mobiusActInt
    simp only [g0, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_add,
      Int.cast_neg]
    have hea : (((e * a : ℕ) : ℤ) : ℂ) = (e : ℂ) * (a : ℂ) := by push_cast; rfl
    have heb' : (((e * b : ℕ) : ℤ) : ℂ) = (e : ℂ) * (b : ℂ) := by push_cast; rfl
    rw [hea, heb']
    have heb : (e : ℂ) * (b : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he_pos))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos))
    rw [eq_div_iff heb]
    linear_combination -hlin
  exact ⟨a, b, e, k, τ₁, τ₂, ha_pos, hb_pos, hcop, he_pos, huniq, he_pow, he_min,
    hH₁, hH₂, hqN₁, hqN₂, hprim, hdet, hmob⟩

/-! ## Part 3: Bivariate UFD equivalence `MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K)` -/

def mv2ToPolyPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) where
  toFun := MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]
  invFun := Polynomial.eval₂
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)
  left_inv P := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp
    | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · simp [hp]
      · simp [hp]
  right_inv p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X, Matrix.cons_val_one]
      have ha : MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
          ![Polynomial.C Polynomial.X, Polynomial.X]
          (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) a) = Polynomial.C a := by
        induction a using Polynomial.induction_on' with
        | add r s hr hs =>
          simp only [map_add, MvPolynomial.eval₂_add, hr, hs]
        | monomial m c =>
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
            MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_X, Matrix.cons_val_zero, RingHom.coe_comp, Function.comp_apply,
            ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [ha, Matrix.cons_val_zero, Polynomial.C_mul_X_pow_eq_monomial]
  map_mul' _ _ := MvPolynomial.eval₂_mul _ _
  map_add' _ _ := MvPolynomial.eval₂_add _ _
  commutes' r := by
    simp [Polynomial.algebraMap_eq]

lemma mv2ToPolyPoly_C {K : Type*} [CommRing K] (a : K) :
    mv2ToPolyPoly K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  change MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X] (MvPolynomial.C a) = Polynomial.C (Polynomial.C a)
  simp

lemma mv2ToPolyPoly_X0 {K : Type*} [CommRing K] :
    mv2ToPolyPoly K (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X] (MvPolynomial.X 0) = Polynomial.C Polynomial.X
  simp

lemma mv2ToPolyPoly_X1 {K : Type*} [CommRing K] :
    mv2ToPolyPoly K (MvPolynomial.X 1) = Polynomial.X := by
  change MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X] (MvPolynomial.X 1) = Polynomial.X
  simp

lemma mv2ToPolyPoly_eval {K : Type*} [Field K] [Algebra K ℂ]
    (P : MvPolynomial (Fin 2) K) (x y : ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (mv2ToPolyPoly K P) =
      MvPolynomial.aeval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [mv2ToPolyPoly_C]
    simp
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    fin_cases i
    · change Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (mv2ToPolyPoly K (MvPolynomial.X 0)) =
        MvPolynomial.aeval ![x, y] (MvPolynomial.X 0)
      rw [mv2ToPolyPoly_X0]
      simp
    · change Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (mv2ToPolyPoly K (MvPolynomial.X 1)) =
        MvPolynomial.aeval ![x, y] (MvPolynomial.X 1)
      rw [mv2ToPolyPoly_X1]
      simp

lemma isUnit_mv2_iff_exists_ne_zero {K : Type*} [Field K]
    (u : MvPolynomial (Fin 2) K) :
    IsUnit u ↔ ∃ κ : K, κ ≠ 0 ∧ u = MvPolynomial.C κ := by
  constructor
  · intro hu
    let e := mv2ToPolyPoly K
    have hu1 : IsUnit (e u) := hu.map e.toRingHom
    have hdeg1 : (e u).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    have hC1 : e u = Polynomial.C ((e u).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
    have hu2 : IsUnit ((e u).coeff 0) := by
      rw [hC1] at hu1
      exact Polynomial.isUnit_C.mp hu1
    have hdeg2 : ((e u).coeff 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hC2 : (e u).coeff 0 = Polynomial.C (((e u).coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg2
    let κ : K := ((e u).coeff 0).coeff 0
    have hκ : κ ≠ 0 := by
      intro h0
      have : (e u).coeff 0 = 0 := by rw [hC2]; change Polynomial.C κ = 0; rw [h0, map_zero]
      exact hu2.ne_zero this
    refine ⟨κ, hκ, ?_⟩
    apply e.injective
    rw [hC1, hC2]
    exact (mv2ToPolyPoly_C κ).symm
  · rintro ⟨κ, hκ, rfl⟩
    exact (IsUnit.mk0 κ hκ).map MvPolynomial.C

/-- If `P, Q ∈ K[X, Y]` are irreducible over a field `K ⊆ ℂ` and share a common zero `(x, y)`
with `x` transcendental over `K`, then `P = C κ * Q` for some nonzero `κ : K`. -/
theorem bivariate_irred_proportional_of_transcendental_root
    {K : Type*} [Field K] [Algebra K ℂ]
    (P Q : MvPolynomial (Fin 2) K) (hP : Irreducible P) (hQ : Irreducible Q)
    (x y : ℂ) (hx : ¬ IsAlgebraic K x)
    (hPx : MvPolynomial.aeval ![x, y] P = 0)
    (hQx : MvPolynomial.aeval ![x, y] Q = 0) :
    ∃ κ : K, κ ≠ 0 ∧ P = MvPolynomial.C κ * Q := by
  let e := mv2ToPolyPoly K
  let p : Polynomial (Polynomial K) := e P
  let q : Polynomial (Polynomial K) := e Q
  have hp_irr : Irreducible p := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hP
  have hq_irr : Irreducible q := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hQ
  have hp_eval : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0 := by
    rw [mv2ToPolyPoly_eval]; exact hPx
  have hq_eval : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0 := by
    rw [mv2ToPolyPoly_eval]; exact hQx
  -- Neither p nor q can have natDegree 0 in Y, else its constant term kills x
  have hnatDeg_pos : ∀ r : Polynomial (Polynomial K), r ≠ 0 →
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y r = 0 → 0 < r.natDegree := by
    intro r hr0 hreval
    by_contra h0
    have hdeg0 : r.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : r.coeff 0 ≠ 0 := by
      intro h; apply hr0; rw [hrC, h, map_zero]
    rw [hrC, Polynomial.eval₂_C] at hreval
    exact hx ⟨r.coeff 0, hc0, hreval⟩
  have hp_deg : 0 < p.natDegree := hnatDeg_pos p hp_irr.ne_zero hp_eval
  have hq_deg : 0 < q.natDegree := hnatDeg_pos q hq_irr.ne_zero hq_eval
  -- Primitive + irreducible in R[Y] (R = K[X]) implies irreducible in (Frac R)[Y]
  have hp_prim : p.IsPrimitive := by
    by_contra hnp
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hnp
    push Not at hnp
    rcases hnp with ⟨r, hdvd, hnu⟩
    rcases hdvd with ⟨s, hs⟩
    rcases hp_irr.isUnit_or_isUnit hs with hCr | hs_u
    · exact hnu (Polynomial.isUnit_C.mp hCr)
    · have hs0 : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hs_u
      have hle := Polynomial.natDegree_C_mul_le r s
      rw [← hs] at hle
      omega
  have hq_prim : q.IsPrimitive := by
    by_contra hnp
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hnp
    push Not at hnp
    rcases hnp with ⟨r, hdvd, hnu⟩
    rcases hdvd with ⟨s, hs⟩
    rcases hq_irr.isUnit_or_isUnit hs with hCr | hs_u
    · exact hnu (Polynomial.isUnit_C.mp hCr)
    · have hs0 : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hs_u
      have hle := Polynomial.natDegree_C_mul_le r s
      rw [← hs] at hle
      omega
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  let pF : Polynomial F := p.map ι
  let qF : Polynomial F := q.map ι
  have hpF_irr : Irreducible pF :=
    (hp_prim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hp_irr
  have hqF_irr : Irreducible qF :=
    (hq_prim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hq_irr
  -- If pF and qF are not associated, Bézout in F[Y] produces a nonzero d ∈ K[X] vanishing at x
  have hassocF : Associated pF qF := by
    by_contra hna
    have hcop : IsCoprime pF qF := by
      have hndvd : ¬ pF ∣ qF := fun h => hna (hpF_irr.associated_of_dvd hqF_irr h)
      exact hpF_irr.coprime_iff_not_dvd.mpr hndvd
    rcases hcop with ⟨uF, vF, huv⟩
    -- Clear denominators for uF and vF
    have hclear : ∀ w : Polynomial F, ∃ (d : Polynomial K) (w0 : Polynomial (Polynomial K)),
        d ≠ 0 ∧ Polynomial.C (ι d) * w = w0.map ι := by
      intro w
      classical
      have hcoeff : ∀ i : ℕ, ∃ (d : Polynomial K) (c : Polynomial K),
          d ≠ 0 ∧ ι d * w.coeff i = ι c := by
        intro i
        rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) (w.coeff i) with
          ⟨⟨c, d⟩, hcd⟩
        refine ⟨d.1, c, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
        dsimp only at hcd
        rw [← hcd]
        exact IsLocalization.mk'_spec' F c d
      choose df cf hdf hcf using hcoeff
      let d : Polynomial K := ∏ i ∈ w.support, df i
      have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdf i
      let w0 : Polynomial (Polynomial K) :=
        ∑ i ∈ w.support, Polynomial.monomial i
          ((∏ j ∈ w.support.erase i, df j) * cf i)
      refine ⟨d, w0, hd0, ?_⟩
      ext n
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, w0, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      by_cases hn : n ∈ w.support
      · rw [Finset.sum_eq_single n]
        · simp only [↓reduceIte, map_mul]
          have hd_split : d = (∏ j ∈ w.support.erase n, df j) * df n :=
            (Finset.prod_erase_mul w.support df hn).symm
          rw [hd_split, map_mul, mul_assoc, hcf n]
        · intro b _ hbn; simp [hbn]
        · intro h; exact absurd hn h
      · have hw0 : w.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [hw0, mul_zero]
        symm
        rw [map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) F)]
        apply Finset.sum_eq_zero
        intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [hbn]
    rcases hclear uF with ⟨du, u0, hdu0, hu0⟩
    rcases hclear vF with ⟨dv, v0, hdv0, hv0⟩
    let d : Polynomial K := du * dv
    have hd0 : d ≠ 0 := mul_ne_zero hdu0 hdv0
    have hmap_eq :
        (Polynomial.C dv * u0 * p + Polynomial.C du * v0 * q).map ι =
          (Polynomial.C d).map ι := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      calc Polynomial.C (ι dv) * u0.map ι * pF + Polynomial.C (ι du) * v0.map ι * qF
          = Polynomial.C (ι dv) * (Polynomial.C (ι du) * uF) * pF +
            Polynomial.C (ι du) * (Polynomial.C (ι dv) * vF) * qF := by rw [← hu0, ← hv0]
        _ = Polynomial.C (ι (du * dv)) * (uF * pF + vF * qF) := by
            simp only [map_mul]; ring
        _ = Polynomial.C (ι d) := by rw [huv, mul_one]
    have hbez : Polynomial.C dv * u0 * p + Polynomial.C du * v0 * q = Polynomial.C d :=
      Polynomial.map_injective ι (IsFractionRing.injective (Polynomial K) F) hmap_eq
    have hev := congr_arg (Polynomial.eval₂ (Polynomial.aeval x).toRingHom y) hbez
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hp_eval, hq_eval, mul_zero, add_zero,
      Polynomial.eval₂_C] at hev
    exact hx ⟨d, hd0, hev.symm⟩
  -- Associated in F[Y] implies associated in K[X][Y] by primitivity (Gauss's lemma)
  rcases hassocF with ⟨uF, huF⟩
  -- uF is a nonzero constant in F[Y], so write uF = C (c / d) with c, d ∈ K[X] nonzero
  have huF_deg : (uF : Polynomial F).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit uF.isUnit
  have huF_C : (uF : Polynomial F) = Polynomial.C ((uF : Polynomial F).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero huF_deg
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K))
    ((uF : Polynomial F).coeff 0) with ⟨⟨c, d⟩, hcd⟩
  dsimp only at hcd
  have hd0 : d.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hc0 : c ≠ 0 := by
    intro hc
    have hu0 : (uF : Polynomial F).coeff 0 = 0 := by rw [← hcd, hc, IsLocalization.mk'_zero]
    have : (uF : Polynomial F) = 0 := by rw [huF_C, hu0, map_zero]
    exact uF.ne_zero this
  have hrel_map : (Polynomial.C c * p).map ι = (Polynomial.C d.1 * q).map ι := by
    simp only [Polynomial.map_mul, Polynomial.map_C]
    have hmul : ι d.1 * (uF : Polynomial F).coeff 0 = ι c := by
      rw [← hcd]; exact IsLocalization.mk'_spec' F c d
    calc Polynomial.C (ι c) * pF
        = Polynomial.C (ι d.1) * (Polynomial.C ((uF : Polynomial F).coeff 0) * pF) := by
            rw [← mul_assoc, ← Polynomial.C_mul, hmul]
      _ = Polynomial.C (ι d.1) * (pF * (uF : Polynomial F)) := by
            rw [← huF_C, mul_comm pF]
      _ = Polynomial.C (ι d.1) * qF := by rw [huF]
  have hrel : Polynomial.C c * p = Polynomial.C d.1 * q :=
    Polynomial.map_injective ι (IsFractionRing.injective (Polynomial K) F) hrel_map
  have hp_dvd : p ∣ Polynomial.C d.1 * q := ⟨Polynomial.C c, by rw [← hrel, mul_comm]⟩
  have hp_dvd_q : p ∣ q := by
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    rcases hprime.dvd_or_dvd hp_dvd with h1 | h2
    · exfalso
      rcases h1 with ⟨s, hs⟩
      have hs0 : s ≠ 0 := by
        intro hs0; rw [hs0, mul_zero] at hs
        exact hd0 (Polynomial.C_eq_zero.mp hs)
      have hdeg := congr_arg Polynomial.natDegree hs
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp_irr.ne_zero hs0] at hdeg
      omega
    · exact h2
  have hassoc : Associated p q := hp_irr.associated_of_dvd hq_irr hp_dvd_q
  have hassoc_mv : Associated P Q := by
    rcases hassoc with ⟨u, hu⟩
    refine ⟨Units.map e.symm.toMulEquiv.toMonoidHom u, ?_⟩
    apply e.injective
    simpa [p, q] using hu
  rcases hassoc_mv with ⟨u, hu⟩
  have hu_inv : IsUnit (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ).1 := (u⁻¹).isUnit
  rcases (isUnit_mv2_iff_exists_ne_zero (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ).1).mp hu_inv
    with ⟨κ, hκ, hκeq⟩
  refine ⟨κ, hκ, ?_⟩
  calc P = P * ((u : MvPolynomial (Fin 2) K) * (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ)) := by simp
    _ = (P * u) * (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) := by rw [mul_assoc]
    _ = Q * (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) := by rw [hu]
    _ = MvPolynomial.C κ * Q := by rw [← hκeq, mul_comm]

/-- Rational descent for bivariate divisibility from `Qbar` to `ℚ`: if `Pq, Qq ∈ ℚ[X, Y]`
satisfy `map ι Qq ∣ map ι Pq` in `Qbar[X, Y]`, then `Qq ∣ Pq` in `ℚ[X, Y]`. -/
lemma mvPolynomial_dvd_of_map_Qbar_dvd
    (Pq Qq : MvPolynomial (Fin 2) ℚ)
    (hdvd : MvPolynomial.map (algebraMap ℚ Qbar) Qq ∣ MvPolynomial.map (algebraMap ℚ Qbar) Pq) :
    Qq ∣ Pq := by
  rcases hdvd with ⟨R, hR⟩
  -- Choose a ℚ-linear functional φ : Qbar →ₗ[ℚ] ℚ with φ 1 = 1
  obtain ⟨φ, hφ1⟩ := Module.Projective.exists_dual_eq_one ℚ (x := (1 : Qbar)) one_ne_zero
  -- Apply φ coefficientwise to R to get R₀ ∈ ℚ[X, Y]
  let R₀ : MvPolynomial (Fin 2) ℚ :=
    ∑ m ∈ R.support, MvPolynomial.monomial m (φ (R.coeff m))
  refine ⟨R₀, ?_⟩
  ext m
  have hcoeff := congr_arg (fun f : MvPolynomial (Fin 2) Qbar => f.coeff m) hR
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_mul] at hcoeff
  have happly := congr_arg φ hcoeff
  have hLHS : φ (algebraMap ℚ Qbar (Pq.coeff m)) = Pq.coeff m := by
    have hsmul : algebraMap ℚ Qbar (Pq.coeff m) = (Pq.coeff m) • (1 : Qbar) := by
      rw [Algebra.smul_def, mul_one]
    rw [hsmul, map_smul, hφ1, smul_eq_mul, mul_one]
  rw [hLHS, map_sum] at happly
  rw [happly, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map]
  have hsmul : algebraMap ℚ Qbar (Qq.coeff x.1) * R.coeff x.2 =
      (Qq.coeff x.1) • (R.coeff x.2) := by
    rw [Algebra.smul_def]
  rw [hsmul, map_smul, smul_eq_mul]
  congr 1
  simp only [R₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hx2 : x.2 ∈ R.support
  · rw [Finset.sum_eq_single x.2]
    · simp
    · intro b _ hbx; simp [hbx]
    · intro h; exact absurd hx2 h
  · have h0 : R.coeff x.2 = 0 := MvPolynomial.notMem_support_iff.mp hx2
    rw [h0, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hbx : b ≠ x.2 := fun h => hx2 (h ▸ hb)
    simp [hbx]

/-- Rational Bertrand 3.25 descent: if `Pq ∈ ℚ[X, Y]` is irreducible over `ℚ` alone (NOT
assuming irreducibility over `Qbar`), `Qint ∈ ℤ[X, Y]` has `Q = map (ℤ→Qbar) Qint` irreducible
over `Qbar`, and both vanish at `(x, y)` with `x` transcendental over `Qbar`, then
`Pq = C κq * map (ℤ→ℚ) Qint` for some `κq ∈ ℚˣ`. -/
theorem bivariate_rat_irred_proportional_of_transcendental_root
    (Pq : MvPolynomial (Fin 2) ℚ) (hPq_irr : Irreducible Pq)
    (Qint : MvPolynomial (Fin 2) ℤ)
    (hQ_irr : Irreducible (MvPolynomial.map (algebraMap ℤ Qbar) Qint))
    (x y : ℂ) (hx : ¬ IsAlgebraic Qbar x)
    (hPx : MvPolynomial.aeval ![x, y] Pq = 0)
    (hQx : MvPolynomial.aeval ![x, y] Qint = 0) :
    ∃ κq : ℚ, κq ≠ 0 ∧ Pq = MvPolynomial.C κq * MvPolynomial.map (algebraMap ℤ ℚ) Qint := by
  let PQbar : MvPolynomial (Fin 2) Qbar := MvPolynomial.map (algebraMap ℚ Qbar) Pq
  let QQbar : MvPolynomial (Fin 2) Qbar := MvPolynomial.map (algebraMap ℤ Qbar) Qint
  let Qrat : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (algebraMap ℤ ℚ) Qint
  have hQQbar_eq : QQbar = MvPolynomial.map (algebraMap ℚ Qbar) Qrat := by
    simp only [QQbar, Qrat, MvPolynomial.map_map]
    congr 1
  have hPQbar_ne : PQbar ≠ 0 := by
    intro h
    exact hPq_irr.ne_zero
      (MvPolynomial.map_injective (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective (by simpa using h))
  have hPQbar_eval : MvPolynomial.aeval (R := Qbar) ![x, y] PQbar = 0 := by
    have h1 : MvPolynomial.aeval (R := Qbar) ![x, y] PQbar = MvPolynomial.aeval ![x, y] Pq := by
      simp only [PQbar, MvPolynomial.aeval_map_algebraMap]
    rw [h1]; exact hPx
  have hQQbar_eval : MvPolynomial.aeval (R := Qbar) ![x, y] QQbar = 0 := by
    have h1 : MvPolynomial.aeval (R := Qbar) ![x, y] QQbar = MvPolynomial.aeval ![x, y] Qint := by
      simp only [QQbar, MvPolynomial.aeval_map_algebraMap]
    rw [h1]; exact hQx
  -- Factor PQbar into irreducibles in the UFD MvPolynomial (Fin 2) Qbar
  have hfactors := UniqueFactorizationMonoid.factors_prod hPQbar_ne
  rcases hfactors with ⟨u, hu⟩
  -- Since aeval (factors.prod) = 0 (as u is a unit so aeval u ≠ 0), some irreducible factor vanishes
  have hprod_eval : MvPolynomial.aeval (R := Qbar) ![x, y]
      (UniqueFactorizationMonoid.factors PQbar).prod = 0 := by
    have hu_eval : MvPolynomial.aeval (R := Qbar) ![x, y] (u : MvPolynomial (Fin 2) Qbar) ≠ 0 := by
      have hu' : IsUnit (MvPolynomial.aeval (R := Qbar) ![x, y] (u : MvPolynomial (Fin 2) Qbar)) :=
        u.isUnit.map (MvPolynomial.aeval (R := Qbar) ![x, y]).toRingHom
      exact hu'.ne_zero
    have hmul : MvPolynomial.aeval (R := Qbar) ![x, y]
        ((UniqueFactorizationMonoid.factors PQbar).prod * u) = 0 := by
      rw [hu]; exact hPQbar_eval
    rw [map_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hu_eval
  have hex_fac : ∃ P₁ ∈ UniqueFactorizationMonoid.factors PQbar,
      MvPolynomial.aeval (R := Qbar) ![x, y] P₁ = 0 := by
    have hmap : ((UniqueFactorizationMonoid.factors PQbar).map
        (MvPolynomial.aeval (R := Qbar) ![x, y])).prod = 0 := by
      rw [Multiset.prod_hom]; exact hprod_eval
    rw [Multiset.prod_eq_zero_iff] at hmap
    rcases Multiset.mem_map.mp hmap with ⟨P₁, hP₁_mem, hP₁_zero⟩
    exact ⟨P₁, hP₁_mem, hP₁_zero⟩
  rcases hex_fac with ⟨P₁, hP₁_mem, hP₁_zero⟩
  have hP₁_irr : Irreducible P₁ := UniqueFactorizationMonoid.irreducible_of_factor P₁ hP₁_mem
  have hP₁_dvd : P₁ ∣ PQbar :=
    dvd_trans (Multiset.dvd_prod hP₁_mem) ⟨u, hu.symm⟩
  rcases bivariate_irred_proportional_of_transcendental_root P₁ QQbar hP₁_irr hQ_irr x y hx
    hP₁_zero hQQbar_eval with ⟨κ, hκ, hP₁_eq⟩
  have hQQbar_dvd : QQbar ∣ PQbar := by
    rcases hP₁_dvd with ⟨S, hS⟩
    refine ⟨MvPolynomial.C κ * S, ?_⟩
    rw [hS, hP₁_eq]
    ring
  rw [hQQbar_eq] at hQQbar_dvd
  have hQrat_dvd : Qrat ∣ Pq := mvPolynomial_dvd_of_map_Qbar_dvd Pq Qrat hQQbar_dvd
  rcases hQrat_dvd with ⟨R₀, hR₀⟩
  have hQrat_not_unit : ¬ IsUnit Qrat := by
    intro hu
    have hQQbar_u : IsUnit QQbar := by
      rw [hQQbar_eq]
      exact hu.map (MvPolynomial.map (algebraMap ℚ Qbar))
    exact hQ_irr.not_isUnit hQQbar_u
  have hR₀_unit : IsUnit R₀ := (hPq_irr.isUnit_or_isUnit hR₀).resolve_left hQrat_not_unit
  rcases (isUnit_mv2_iff_exists_ne_zero R₀).mp hR₀_unit with ⟨κq, hκq, hR₀_eq⟩
  exact ⟨κq, hκq, by rw [hR₀, hR₀_eq, mul_comm]⟩

end ModularSchanuel.Proofs

