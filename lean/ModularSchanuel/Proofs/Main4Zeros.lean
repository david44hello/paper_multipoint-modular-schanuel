/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import ModularSchanuel.Defs.Inputs
public import ModularSchanuel.Proofs.TrdegLib
public import ModularSchanuel.Proofs.RamanujanFM
public import ModularSchanuel.Proofs.BertrandAlgebra
public import ModularSchanuel.Proofs.Main23
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 6: Pointwise Algebraic-`E₂` Independence (Theorem 1.5), `E₂`-Zeros (Corollary 1.6),
# and Sebbar's Conjecture 13.2 (Remark 6.4)

Genuine Lean derivations over `ℂ` and `Qbar`:
- `thm_1_5_main4_proof`: Steps 1--4 (automatic non-CM exclusion, `c_M ≠ 0` isogeny exclusion,
  `c_M = 0` upper-triangular exclusion via `Q(Y₄, Y₆) ≡ 0`, and `4m + 1` algebraic independence
  with automatic `ℚ`-linear independence of `1, τ₁, ..., τ_m`).
- `cor_1_6_e2_zeros_proof`: Both `(E₄, E₆)` and `(j, j')` `4m + 1` independence at `E₂`-zeros.
- `rem_6_4_sebbar_proof`: Sebbar's Conjecture 13.2 (`trdeg ≥ 4` for non-CM lattices and
  `trdeg = 4` at `E₂`-zeros).
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Proofs

open ModularSchanuel ModularSchanuel.TrdegLib Set

/-! ## Helper lemmas for Theorem 1.5 -/

lemma linearIndependent_one_inH {τ : ℂ} (hH : InH τ) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) (![τ] : Fin 1 → ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Rat.smul_def, mul_one] at hg
  have him := congr_arg Complex.im hg
  simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
    zero_mul, zero_add, add_zero, Complex.zero_im] at him
  have hg1 : g 1 = 0 :=
    Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right (ne_of_gt hH))
  have hg0 : g 0 = 0 := by
    rw [hg1] at hg; simp only [Rat.cast_zero, zero_mul, add_zero] at hg
    exact Rat.cast_eq_zero.mp hg
  intro i; fin_cases i
  · exact hg0
  · exact hg1

lemma linearIndependent_one_nonCM_mobius {τ₁ τ₂ : ℂ}
    (hH₁ : InH τ₁) (hNonCM : ¬ IsCM τ₁)
    {A : Matrix (Fin 2) (Fin 2) ℚ} (hdet : 0 < A.det) (hcM : A 1 0 ≠ 0)
    (hτ₂ : τ₂ = mobiusAct A τ₁) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) (![τ₁, τ₂] : Fin 2 → ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let v2 : Fin 3 → ℂ := Fin.cons (1 : ℂ) (![τ₁, τ₂] : Fin 2 → ℂ)
  change ∑ k : Fin 3, g k • v2 k = 0 at hg
  rw [Fin.sum_univ_three] at hg
  have h1 : (g 0 : ℂ) + (g 1 : ℂ) * τ₁ + (g 2 : ℂ) * τ₂ = 0 := by
    have hv0 : v2 0 = 1 := rfl
    have hv1 : v2 1 = τ₁ := rfl
    have hv2 : v2 2 = τ₂ := rfl
    rw [hv0, hv1, hv2] at hg
    simpa [Rat.smul_def, add_assoc] using hg
  have hden : (A 1 0 : ℂ) * τ₁ + (A 1 1 : ℂ) ≠ 0 := mobius_denom_ne_zero hdet hH₁
  -- Clear denominator (cM * τ₁ + d)
  have hquad :
      ((g 1 * A 1 0 : ℚ) : ℂ) * τ₁ ^ 2 +
      ((g 0 * A 1 0 + g 1 * A 1 1 + g 2 * A 0 0 : ℚ) : ℂ) * τ₁ +
      ((g 0 * A 1 1 + g 2 * A 0 1 : ℚ) : ℂ) = 0 := by
    rw [hτ₂] at h1
    unfold mobiusAct at h1
    have hmul := congr_arg (· * ((A 1 0 : ℂ) * τ₁ + (A 1 1 : ℂ))) h1
    simp only [zero_mul, add_mul] at hmul
    have hcancel : (g 2 : ℂ) * (((A 0 0 : ℂ) * τ₁ + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * τ₁ + (A 1 1 : ℂ))) *
        ((A 1 0 : ℂ) * τ₁ + (A 1 1 : ℂ)) = (g 2 : ℂ) * ((A 0 0 : ℂ) * τ₁ + (A 0 1 : ℂ)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden]
    rw [hcancel] at hmul
    push_cast
    linear_combination hmul
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hlead : g 1 * A 1 0 ≠ 0 := mul_ne_zero h1 hcM
    apply hNonCM
    refine ⟨hH₁, (g 0 * A 1 0 + g 1 * A 1 1 + g 2 * A 0 0) / (g 1 * A 1 0),
      (g 0 * A 1 1 + g 2 * A 0 1) / (g 1 * A 1 0), ?_⟩
    have hleadC : ((g 1 * A 1 0 : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hlead
    push_cast
    field_simp [hleadC]
    push_cast at hquad
    linear_combination hquad
  rw [hg1] at hquad
  simp only [zero_mul, add_zero, zero_add, Rat.cast_zero] at hquad
  let v1 : Fin 2 → ℂ := Fin.cons (1 : ℂ) (![τ₁] : Fin 1 → ℂ)
  have hLI1 : LinearIndependent ℚ v1 := linearIndependent_one_inH hH₁
  have hrel1 : ∑ k : Fin 2,
      (![g 0 * A 1 1 + g 2 * A 0 1, g 0 * A 1 0 + g 2 * A 0 0] : Fin 2 → ℚ) k • v1 k = 0 := by
    rw [Fin.sum_univ_two]
    simp only [v1, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Rat.smul_def, mul_one]
    linear_combination hquad
  have hcoeff := Fintype.linearIndependent_iff.mp hLI1 _ hrel1
  have heq0 : g 0 * A 1 1 + g 2 * A 0 1 = 0 := hcoeff 0
  have heq1 : g 0 * A 1 0 + g 2 * A 0 0 = 0 := hcoeff 1
  have hdet_ne : A.det ≠ 0 := ne_of_gt hdet
  rw [Matrix.det_fin_two] at hdet_ne
  have hg0 : g 0 = 0 := by
    have h : g 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
      linear_combination A 0 0 * heq0 - A 0 1 * heq1
    exact (mul_eq_zero.mp h).resolve_right hdet_ne
  have hg2 : g 2 = 0 := by
    have h : g 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
      linear_combination A 1 1 * heq1 - A 1 0 * heq0
    exact (mul_eq_zero.mp h).resolve_right hdet_ne
  intro i; fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- If `AlgebraicIndependent Qbar ![a, b, x, y]` and `F` is algebraic over `Qbar(a, b)`,
then `x, y` remain algebraically independent over `K_F := Qbar(a, b, F)`. -/
lemma algIndep_over_KF_of_four {a b x y F : ℂ}
    (h4 : AlgIndepQbar ![a, b, x, y])
    (hF : IsAlgOverQbar {a, b} F) :
    AlgebraicIndependent (IntermediateField.adjoin Qbar ({a, b, F} : Set ℂ)) ![x, y] := by
  let KF := IntermediateField.adjoin Qbar ({a, b, F} : Set ℂ)
  -- Helper: anything algebraic over {a, b, F, x} is algebraic over {a, b, x}
  have hKF_to_ab : ∀ z : ℂ, IsAlgOverQbar {a, b, F} z → IsAlgOverQbar {a, b} z := by
    intro z hz
    refine isAlgOverQbar_trans (fun w hw => ?_) hz
    rcases hw with rfl | rfl | rfl
    · exact isAlgOverQbar_of_mem_set (by simp)
    · exact isAlgOverQbar_of_mem_set (by simp)
    · exact hF
  have hx_not_alg : ¬ IsAlgebraic KF x := by
    intro hx
    have hx_ab : IsAlgOverQbar {a, b} x := hKF_to_ab x hx
    have hx_not := not_isAlgOverQbar_of_algIndep (![a, b, x, y] : Fin 4 → ℂ) h4 2
    apply hx_not
    refine isAlgOverQbar_mono ?_ hx_ab
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  rw [algebraicIndependent_iff]
  intro p hp_eval
  by_contra hp_ne
  let e := mv2ToPolyPoly KF
  let q : Polynomial (Polynomial KF) := e p
  have hq_ne : q ≠ 0 := by
    intro h0; apply hp_ne; exact e.injective (by simpa [q] using h0)
  have hq_eval : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0 := by
    rw [mv2ToPolyPoly_eval]; exact hp_eval
  -- Since q ≠ 0, pick its leading coefficient c := q.leadingCoeff ≠ 0 in Polynomial KF
  have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  -- Since x is transcendental over KF, aeval x q.leadingCoeff ≠ 0!
  have hlc_eval_ne : Polynomial.aeval x q.leadingCoeff ≠ 0 := fun h0 =>
    hx_not_alg ⟨q.leadingCoeff, hlc_ne, h0⟩
  -- Build a nonzero polynomial over KFx := adjoin Qbar {a, b, F, x} vanishing at y
  let KFx := IntermediateField.adjoin Qbar ({a, b, F, x} : Set ℂ)
  have hKF_le : KF ≤ KFx := IntermediateField.adjoin.mono Qbar _ _ (by
    intro w hw; rcases hw with rfl | rfl | rfl <;> simp)
  have hx_mem : x ∈ KFx := IntermediateField.subset_adjoin Qbar _ (by simp)
  let evalKFx : Polynomial KF →+* KFx :=
    Polynomial.eval₂RingHom (IntermediateField.inclusion hKF_le).toRingHom ⟨x, hx_mem⟩
  have hevalKFx_val : ∀ r : Polynomial KF, (evalKFx r : ℂ) = Polynomial.aeval x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ =>
      rw [map_add, KFx.coe_add, h₁, h₂, map_add]
    | monomial n c => simp [evalKFx]
  let qy : Polynomial KFx := q.map evalKFx
  have hqy_ne : qy ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f => Polynomial.coeff f q.natDegree) h0
    simp only [qy, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
    exact hlc_eval_ne (by rw [← hevalKFx_val, hc]; rfl)
  have hqy_eval : Polynomial.aeval y qy = 0 := by
    have heq : Polynomial.aeval y qy = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q := by
      simp only [qy, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun r => hevalKFx_val r
    rw [heq]; exact hq_eval
  have hy_KFx : IsAlgOverQbar {a, b, F, x} y := ⟨qy, hqy_ne, hqy_eval⟩
  have hy_abx : IsAlgOverQbar {a, b, x} y := by
    refine isAlgOverQbar_trans (fun w hw => ?_) hy_KFx
    rcases hw with rfl | rfl | rfl | rfl
    · exact isAlgOverQbar_of_mem_set (by simp)
    · exact isAlgOverQbar_of_mem_set (by simp)
    · exact isAlgOverQbar_mono (by intro z hz; rcases hz with rfl | rfl <;> simp) hF
    · exact isAlgOverQbar_of_mem_set (by simp)
  have hy_not := not_isAlgOverQbar_of_algIndep (![a, b, x, y] : Fin 4 → ℂ) h4 3
  apply hy_not
  refine isAlgOverQbar_mono ?_ hy_abx
  intro w hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩

/-- Extract a finite `ℚ`-basis `τSub : Fin r → ℂ` (as a subtuple of `τ : Fin m → ℂ`)
such that `Fin.cons 1 τSub` is `ℚ`-linearly independent and spans `insert 1 (Set.range τ)`. -/
lemma exists_rat_basis_mod_one {m : ℕ} (τ : Fin m → ℂ) :
    ∃ (r : ℕ) (τSub : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (1 : ℂ) τSub) ∧
      Set.range τSub ⊆ Set.range τ ∧
      ∀ i : Fin m, τ i ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τSub)) := by
  classical
  -- Induct on m!
  induction m with
  | zero =>
    refine ⟨0, Fin.elim0, ?_, by simp, fun i => Fin.elim0 i⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    simp only [Fin.cons_zero, Algebra.smul_def, mul_one] at hg
    exact Rat.cast_eq_zero.mp hg
  | succ k ih =>
    rcases ih (fun i : Fin k => τ i.castSucc) with ⟨r, τSub, hLI, hSub, hSpan⟩
    by_cases hmem : τ (Fin.last k) ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τSub))
    · refine ⟨r, τSub, hLI, ?_, ?_⟩
      · intro x hx
        rcases hSub hx with ⟨i, rfl⟩
        exact ⟨i.castSucc, rfl⟩
      · intro i
        refine Fin.lastCases hmem (fun j => hSpan j) i
    · refine ⟨r + 1, Fin.snoc τSub (τ (Fin.last k)), ?_, ?_, ?_⟩
      · -- Extend linear independence by τ (Fin.last k) ∉ span(1, τSub)
        have hEqSpan : Submodule.span ℚ (Set.range (Fin.cons (1 : ℂ) τSub)) =
            Submodule.span ℚ (insert (1 : ℂ) (Set.range τSub)) := by
          congr 1; ext y; simp only [Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro ⟨i, rfl⟩; refine Fin.cases (Or.inl rfl) (fun ν => Or.inr ⟨ν, rfl⟩) i
          · rintro (rfl | ⟨ν, rfl⟩)
            · exact ⟨0, rfl⟩
            · exact ⟨ν.succ, rfl⟩
        rw [← hEqSpan] at hmem
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        have hlast_val : Fin.cons (α := fun _ => ℂ) (1 : ℂ) (Fin.snoc τSub (τ (Fin.last k))) (Fin.last (r + 1)) =
            τ (Fin.last k) := by
          have : Fin.last (r + 1) = (Fin.last r).succ := rfl
          rw [this, Fin.cons_succ, Fin.snoc_last]
        have hcast_val : ∀ j : Fin (r + 1),
            Fin.cons (α := fun _ => ℂ) (1 : ℂ) (Fin.snoc τSub (τ (Fin.last k))) j.castSucc =
              Fin.cons (α := fun _ => ℂ) (1 : ℂ) τSub j := by
          intro j
          refine Fin.cases (by simp) (fun ν => by
            have : ν.succ.castSucc = (ν.castSucc).succ := rfl
            rw [this, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]) j
        simp only [hlast_val, hcast_val] at hg
        have hglast : g (Fin.last (r + 1)) = 0 := by
          by_contra hne
          apply hmem
          have hτeq : τ (Fin.last k) =
              ∑ j : Fin (r + 1), (-(g (Fin.last (r + 1)))⁻¹ * g j.castSucc) • Fin.cons (1 : ℂ) τSub j := by
            have h1 : g (Fin.last (r + 1)) • τ (Fin.last k) =
                -(∑ j : Fin (r + 1), g j.castSucc • Fin.cons (1 : ℂ) τSub j) :=
              eq_neg_of_add_eq_zero_right hg
            have h2 := congr_arg ((g (Fin.last (r + 1)))⁻¹ • ·) h1
            rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
            convert h2 using 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, neg_mul, neg_smul]
          rw [hτeq]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        rw [hglast, zero_smul, add_zero] at hg
        have hgcast := Fintype.linearIndependent_iff.mp hLI (fun j => g j.castSucc) hg
        intro i
        exact Fin.lastCases hglast hgcast i
      · rintro x ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact ⟨Fin.last k, rfl⟩
        · rw [Fin.snoc_castSucc]
          rcases hSub ⟨j, rfl⟩ with ⟨a, ha⟩
          exact ⟨a.castSucc, ha⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Fin.last r, by simp⟩)
        · refine Submodule.span_mono ?_ (hSpan j)
          intro z hz
          rcases hz with rfl | ⟨ν, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨ν.castSucc, by simp⟩

/-- Algebraic independence of `τ : Fin m → ℂ` over `Qbar` implies `ℚ`-linear independence
of `1, τ₁, ..., τ_m`. -/
lemma linearIndependent_cons_one_of_algIndepQbar {m : ℕ} (τ : Fin m → ℂ)
    (hInd : AlgIndepQbar τ) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) τ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, mul_one] at hg
  let P : MvPolynomial (Fin m) Qbar :=
    MvPolynomial.C (algebraMap ℚ Qbar (g 0)) +
      ∑ i : Fin m, MvPolynomial.C (algebraMap ℚ Qbar (g i.succ)) * MvPolynomial.X i
  have hPzero : MvPolynomial.aeval (R := Qbar) τ P = 0 := by
    simp only [P, map_add, MvPolynomial.aeval_C, map_sum, map_mul, MvPolynomial.aeval_X]
    exact hg
  have hP0 : P = 0 := algebraicIndependent_iff.mp hInd P hPzero
  have hg0 : g 0 = 0 := by
    have hc := congr_arg (fun f : MvPolynomial (Fin m) Qbar => f.coeff 0) hP0
    dsimp only [P] at hc
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
    simp only [↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    have hsum0 : ∑ i : Fin m, algebraMap ℚ Qbar (g i.succ) *
        (if Finsupp.single i 1 = (0 : Fin m →₀ ℕ) then (1 : Qbar) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : Finsupp.single i 1 ≠ (0 : Fin m →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne]
    rw [hsum0, add_zero] at hc
    exact (algebraMap ℚ Qbar).injective (by simpa using hc)
  have hgi : ∀ i : Fin m, g i.succ = 0 := by
    intro i
    have hc := congr_arg (fun f : MvPolynomial (Fin m) Qbar => f.coeff (Finsupp.single i 1)) hP0
    dsimp only [P] at hc
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    have h0ne : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [if_neg h0ne, zero_add] at hc
    rw [Finset.sum_eq_single i] at hc
    · simp only [↓reduceIte, mul_one] at hc
      exact (algebraMap ℚ Qbar).injective (by simpa using hc)
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
        hji (Finsupp.single_left_injective one_ne_zero h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  intro k
  exact Fin.cases hg0 hgi k

/-! ## Theorem 1.5: Pointwise algebraic-`E₂` independence (Steps 1--4) -/

lemma thm_1_5_main4_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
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
        | ⟨3, _⟩ => M.E6 (τ p.1))) := by
  -- Step 1: Automatic non-CM exclusion
  have hNonCM : ∀ i, ¬ IsCM (τ i) := by
    intro i hCM
    rcases hCM with ⟨hH, u, v, hquad⟩
    rcases cm_params_pos hH hquad with ⟨hv, hτQ, hcoeff_ne⟩
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![-u, -v], ![1, 0]]
    have hAdet : 0 < A.det := by
      rw [Matrix.det_fin_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hτ_ne : τ i ≠ 0 := by intro h0; rw [h0] at hH; simp [InH] at hH
    have hmob : mobiusAct A (τ i) = τ i := by
      unfold mobiusAct
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_neg, Rat.cast_one,
        Rat.cast_zero, one_mul, add_zero]
      rw [div_eq_iff hτ_ne]; linear_combination -hquad
    have hFM_eq : FMVal M.E2 A (τ i) = ((v : ℂ) / τ i ^ 2 - 1) * M.E2 (τ i) - 12 / (theta * τ i) := by
      unfold FMVal
      rw [hmob]
      have hAdet_eq : (A.det : ℂ) = (v : ℂ) := by
        rw [Matrix.det_fin_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
      rw [hAdet_eq]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_one, Rat.cast_zero,
        one_mul, add_zero, mul_one]
      field_simp [hτ_ne, theta_ne_zero]
    -- θ is algebraic over S0 := {qNome (τ i), E₄(τ i), E₆(τ i)}
    let S0 : Set ℂ := {qNome (τ i), M.E4 (τ i), M.E6 (τ i)}
    have hE2_S0 : IsAlgOverQbar S0 (M.E2 (τ i)) := by
      refine isAlgOverQbar_trans (fun y hy => ?_) (hE2Alg i)
      rcases hy with rfl | rfl
      · exact isAlgOverQbar_of_mem_Qbar hτQ
      · exact isAlgOverQbar_of_mem_set (by simp [S0])
    have hFM_S0 : IsAlgOverQbar S0 (FMVal M.E2 A (τ i)) :=
      isAlgOverQbar_mono (by intro y hy; rcases hy with rfl | rfl <;> simp [S0])
        (isAlgOverQbar_FMVal M L62 hAdet hH)
    have hθ_inv_eq : theta⁻¹ = (τ i / 12) * (((v : ℂ) / τ i ^ 2 - 1) * M.E2 (τ i) - FMVal M.E2 A (τ i)) := by
      rw [hFM_eq]; field_simp [theta_ne_zero, hτ_ne]; ring
    have hθ_S0 : IsAlgOverQbar S0 theta := by
      have hinv : IsAlgOverQbar S0 theta⁻¹ := by
        rw [hθ_inv_eq]
        have hτS0 : IsAlgOverQbar S0 (τ i) := isAlgOverQbar_of_mem_Qbar hτQ
        have hvS0 : IsAlgOverQbar S0 (v : ℂ) := isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar v)
        have h12S0 : IsAlgOverQbar S0 (12 : ℂ) := isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact (hτS0.mul h12S0.inv).mul (((hvS0.mul (hτS0.pow 2).inv).sub isAlgebraic_one).mul hE2_S0 |>.sub hFM_S0)
      have h2 : IsAlgebraic (IntermediateField.adjoin Qbar S0) theta := by simpa using hinv.inv
      exact h2
    have hπ_S0 : IsAlgOverQbar S0 (Real.pi : ℂ) := by
      have hπeq : (Real.pi : ℂ) = theta * (2 * Complex.I)⁻¹ := by
        unfold theta; field_simp [Complex.I_ne_zero]
      rw [hπeq]
      exact hθ_S0.mul (isAlgOverQbar_of_mem_Qbar (Qbar.mul_mem (nat_mem_Qbar 2) I_mem_Qbar)).inv
    -- trdeg(S0) ≤ 2 since trdeg({E₄, E₆}) ≤ 1
    have htrdeg_S0 : trdegQbar S0 ≤ 2 := by
      have h1 := (lem_6_2_FM_CM_proof M L62 (τ i) ⟨hH, u, v, hquad⟩).1
      have h2 : trdegQbar S0 ≤ trdegQbar {M.E4 (τ i), M.E6 (τ i)} + 1 := by
        simpa [S0] using trdegQbar_insert_le {M.E4 (τ i), M.E6 (τ i)} (qNome (τ i))
      exact h2.trans (add_le_add h1 le_rfl |>.trans (by norm_num))
    -- Yet Main1PaperEngine on ![τ i] and ![theta * τ i] gives ≥ 3!
    have hLI : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν : Fin 1 => (![theta * τ i] : Fin 1 → ℂ) ν / theta)) := by
      have hfun : (fun ν : Fin 1 => (![theta * τ i] : Fin 1 → ℂ) ν / theta) = ![τ i] := by
        ext ν; fin_cases ν; simp [mul_div_cancel_left₀ _ theta_ne_zero]
      rw [hfun]; exact linearIndependent_one_inH hH
    have hfull := E.full_rank_trdeg ![τ i] ![theta * τ i] (fun a => by fin_cases a; exact hH) hLI
    have hc1 : countCMFields (![τ i] : Fin 1 → ℂ) = 1 :=
      countCMFields_of_distinct ![τ i] (fun b => by fin_cases b; exact ⟨hH, u, v, hquad⟩)
        (fun b₁ b₂ hne => by fin_cases b₁; fin_cases b₂; exact absurd rfl hne)
    rw [hc1] at hfull
    have h3le : ((3 : ℕ) : Cardinal) ≤ trdegQbar (fullRankGenSet M.E2 M.E4 M.E6 ![τ i] ![theta * τ i]) :=
      le_trans (Nat.cast_le.mpr (by omega)) hfull
    have hfull_S0 : ∀ x ∈ fullRankGenSet M.E2 M.E4 M.E6 ![τ i] ![theta * τ i], IsAlgOverQbar S0 x := by
      intro x hx
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact hπ_S0
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
          fin_cases a
          rcases ha with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_Qbar hτQ
          · exact hE2_S0
          · exact isAlgOverQbar_of_mem_set (by simp [S0])
          · exact isAlgOverQbar_of_mem_set (by simp [S0])
        · rcases Set.mem_iUnion.mp hx_tor with ⟨a, ha⟩
          fin_cases a
          rcases ha with rfl | rfl
          · exact hθ_S0.mul (isAlgOverQbar_of_mem_Qbar hτQ)
          · change IsAlgOverQbar S0 (qNome (τ i))
            exact isAlgOverQbar_of_mem_set (by simp [S0])
    have hcontra : ((3 : ℕ) : Cardinal.{0}) ≤ ((2 : ℕ) : Cardinal.{0}) :=
      h3le.trans ((trdegQbar_le_of_isAlg hfull_S0).trans htrdeg_S0)
    have h32 : (3 : ℕ) ≤ 2 := Nat.cast_le.mp hcontra
    omega
  -- Steps 2 & 3: Pairwise non-isogenous
  have hNonIso : ∀ i j, i ≠ j → ¬ IsIsogenous (τ i) (τ j) := by
    intro i j hij ⟨A, hAdet, hτj_eq⟩
    by_cases hcM : A 1 0 ≠ 0
    · -- Step 2: Exclude isogenies with c_M ≠ 0
      have hLI2 := linearIndependent_one_nonCM_mobius (hτH i) (hNonCM i) hAdet hcM hτj_eq
      have hLIζ : LinearIndependent ℚ (Fin.cons (1 : ℂ)
          (fun ν : Fin 2 => (![theta * τ i, theta * τ j] : Fin 2 → ℂ) ν / theta)) := by
        have hfun : (fun ν : Fin 2 => (![theta * τ i, theta * τ j] : Fin 2 → ℂ) ν / theta) = ![τ i, τ j] := by
          ext ν; fin_cases ν <;> simp [mul_div_cancel_left₀ _ theta_ne_zero]
        rw [hfun]; exact hLI2
      have hfull := E.full_rank_trdeg ![τ i] ![theta * τ i, theta * τ j]
        (fun a => by fin_cases a; exact hτH i) hLIζ
      have hm1 : countNonCMOrbits (![τ i] : Fin 1 → ℂ) = 1 :=
        countNonCMOrbits_of_distinct ![τ i] (fun a => by fin_cases a; exact hτH i)
          (fun a => by fin_cases a; exact hNonCM i)
          (fun a b hne => by fin_cases a; fin_cases b; exact absurd rfl hne)
      rw [hm1, countCMFields_eq_zero_of_nonCM ![τ i] (fun a => by fin_cases a; exact hNonCM i)] at hfull
      let f6 : Fin 6 → ℂ := ![(Real.pi : ℂ), τ i, qNome (τ i), qNome (τ j), M.E4 (τ i), M.E6 (τ i)]
      have hInd6 : AlgIndepQbar f6 := by
        apply algIndepQbar_of_isAlg_le_trdeg f6
          (S := fullRankGenSet M.E2 M.E4 M.E6 ![τ i] ![theta * τ i, theta * τ j])
        · intro x hx
          have hπ_in : (Real.pi : ℂ) ∈ Set.range f6 := ⟨0, rfl⟩
          have hθ_alg : IsAlgOverQbar (Set.range f6) theta :=
            isAlgOverQbar_of_mem (theta_mem_adjoin_pi hπ_in)
          unfold fullRankGenSet at hx
          rcases hx with rfl | hx_union
          · exact isAlgOverQbar_of_mem_set hπ_in
          · rcases hx_union with hx_mod | hx_tor
            · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
              fin_cases a
              rcases ha with rfl | rfl | rfl | rfl
              · exact isAlgOverQbar_of_mem_set ⟨1, rfl⟩
              · refine isAlgOverQbar_mono ?_ (hE2Alg i)
                intro y hy; rcases hy with rfl | rfl
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
              · exact isAlgOverQbar_of_mem_set ⟨4, rfl⟩
              · exact isAlgOverQbar_of_mem_set ⟨5, rfl⟩
            · rcases Set.mem_iUnion.mp hx_tor with ⟨a, ha⟩
              fin_cases a
              · rcases ha with rfl | rfl
                · exact hθ_alg.mul (isAlgOverQbar_of_mem_set ⟨1, rfl⟩)
                · exact isAlgOverQbar_of_mem_set ⟨2, rfl⟩
              · rcases ha with rfl | rfl
                · have hτj_alg : IsAlgOverQbar (Set.range f6) (τ j) := by
                    rw [hτj_eq]; unfold mobiusAct
                    apply isAlgOverQbar_of_mem
                    set K := IntermediateField.adjoin Qbar (Set.range f6)
                    have hτiK : τ i ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨1, rfl⟩
                    exact K.div_mem
                      (K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
                        (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩))
                      (K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
                        (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩))
                  exact hθ_alg.mul hτj_alg
                · exact isAlgOverQbar_of_mem_set ⟨3, rfl⟩
        · simpa using hfull
      -- π is NOT algebraic over S5 := {τ i, q(τ i), q(τ j), E₄(τ i), E₆(τ i)}
      have hπ_not_alg := not_isAlgOverQbar_of_algIndep f6 hInd6 0
      -- Yet FMVal equation solves for 1/θ over S5!
      let S5 : Set ℂ := f6 '' {k : Fin 6 | k ≠ 0}
      have hτi_S5 : τ i ∈ S5 := ⟨1, by decide, rfl⟩
      have hqi_S5 : qNome (τ i) ∈ S5 := ⟨2, by decide, rfl⟩
      have hqj_S5 : qNome (τ j) ∈ S5 := ⟨3, by decide, rfl⟩
      have hE4_S5 : M.E4 (τ i) ∈ S5 := ⟨4, by decide, rfl⟩
      have hE6_S5 : M.E6 (τ i) ∈ S5 := ⟨5, by decide, rfl⟩
      have hτj_S5 : IsAlgOverQbar S5 (τ j) := by
        rw [hτj_eq]; unfold mobiusAct
        apply isAlgOverQbar_of_mem
        set K := IntermediateField.adjoin Qbar S5
        have hτiK : τ i ∈ K := IntermediateField.subset_adjoin Qbar _ hτi_S5
        exact K.div_mem
          (K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
            (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩))
          (K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
            (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩))
      have hE2i_S5 : IsAlgOverQbar S5 (M.E2 (τ i)) :=
        isAlgOverQbar_mono (by intro y hy; rcases hy with rfl | rfl; exact hτi_S5; exact hqi_S5) (hE2Alg i)
      have hE2j_S5 : IsAlgOverQbar S5 (M.E2 (τ j)) := by
        refine isAlgOverQbar_trans (fun y hy => ?_) (hE2Alg j)
        rcases hy with rfl | rfl
        · exact hτj_S5
        · exact isAlgOverQbar_of_mem_set hqj_S5
      have hFM_S5 : IsAlgOverQbar S5 (FMVal M.E2 A (τ i)) :=
        isAlgOverQbar_mono (by intro y hy; rcases hy with rfl | rfl; exact hE4_S5; exact hE6_S5)
          (isAlgOverQbar_FMVal M L62 hAdet (hτH i))
      have hden_ne : (A 1 0 : ℂ) * τ i + (A 1 1 : ℂ) ≠ 0 := mobius_denom_ne_zero hAdet (hτH i)
      have hcMC : (A 1 0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hcM
      have hθ_inv_eq : theta⁻¹ =
          (((A 1 0 : ℂ) * τ i + (A 1 1 : ℂ)) / (12 * (A 1 0 : ℂ))) *
            (((A.det : ℂ) * M.E2 (τ j)) / ((A 1 0 : ℂ) * τ i + (A 1 1 : ℂ)) ^ 2 -
              M.E2 (τ i) - FMVal M.E2 A (τ i)) := by
        unfold FMVal
        rw [← hτj_eq]
        field_simp [theta_ne_zero, hden_ne, hcMC]
        ring
      have hθ_S5 : IsAlgOverQbar S5 theta := by
        have hden_alg : IsAlgOverQbar S5 ((A 1 0 : ℂ) * τ i + (A 1 1 : ℂ)) :=
          ((isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (A 1 0))).mul (isAlgOverQbar_of_mem_set hτi_S5)).add
            (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (A 1 1)))
        have h12c_alg : IsAlgOverQbar S5 (12 * (A 1 0 : ℂ)) :=
          (isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)).mul (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (A 1 0)))
        have hdet_alg : IsAlgOverQbar S5 (A.det : ℂ) := isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar A.det)
        have hinv : IsAlgOverQbar S5 theta⁻¹ := by
          rw [hθ_inv_eq, div_eq_mul_inv, div_eq_mul_inv]
          exact (hden_alg.mul h12c_alg.inv).mul
            (((hdet_alg.mul hE2j_S5).mul (hden_alg.pow 2).inv).sub hE2i_S5 |>.sub hFM_S5)
        have h2 : IsAlgebraic (IntermediateField.adjoin Qbar S5) theta := by simpa using hinv.inv
        exact h2
      have hπ_S5 : IsAlgOverQbar S5 (Real.pi : ℂ) := by
        have hπeq : (Real.pi : ℂ) = theta * (2 * Complex.I)⁻¹ := by
          unfold theta; field_simp [Complex.I_ne_zero]
        rw [hπeq]
        exact hθ_S5.mul (isAlgOverQbar_of_mem_Qbar (Qbar.mul_mem (nat_mem_Qbar 2) I_mem_Qbar)).inv
      exact hπ_not_alg hπ_S5
    · -- Step 3: Exclude upper-triangular isogenies with c_M = 0
      push Not at hcM
      -- Rescale A = [[a0, b0], [0, d0]] into integer matrix [[a, b], [0, d]] with a, d > 0
      rw [Matrix.det_fin_two, hcM, mul_zero, sub_zero] at hAdet
      have hd0_ne : A 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at hAdet; exact lt_irrefl 0 hAdet
      let p : ℚ := A 0 0 / A 1 1
      let q_rat : ℚ := A 0 1 / A 1 1
      have hp_pos : 0 < p := div_pos_iff.mpr (mul_pos_iff.mp hAdet)
      have hτj_lin : τ j = (p : ℂ) * τ i + (q_rat : ℂ) := by
        rw [hτj_eq]; unfold mobiusAct
        rw [hcM]; simp only [Rat.cast_zero, zero_mul, zero_add]
        have hd0C : (A 1 1 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd0_ne
        dsimp [p, q_rat]; push_cast; field_simp [hd0C]
      let d_nat : ℕ := p.den * q_rat.den
      have hd_pos : 0 < d_nat := Nat.mul_pos p.pos q_rat.pos
      have ha_int_pos : 0 < p.num * (q_rat.den : ℤ) :=
        mul_pos (Rat.num_pos.mpr hp_pos) (Int.natCast_pos.mpr q_rat.pos)
      let a_nat : ℕ := (p.num * (q_rat.den : ℤ)).toNat
      have ha_pos : 0 < a_nat := by omega
      have ha_cast : (a_nat : ℤ) = p.num * (q_rat.den : ℤ) := Int.toNat_of_nonneg (by omega)
      let b_int : ℤ := q_rat.num * (p.den : ℤ)
      have hp_eq : (p : ℚ) = (a_nat : ℚ) / (d_nat : ℚ) := by
        have hd_ne : (d_nat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        rw [eq_div_iff hd_ne]
        calc p * (d_nat : ℚ) = (p * (p.den : ℚ)) * (q_rat.den : ℚ) := by dsimp [d_nat]; push_cast; ring
          _ = (p.num : ℚ) * (q_rat.den : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = ((a_nat : ℤ) : ℚ) := by rw [ha_cast]; push_cast; ring
          _ = (a_nat : ℚ) := by push_cast; rfl
      have hq_eq : (q_rat : ℚ) = (b_int : ℚ) / (d_nat : ℚ) := by
        have hd_ne : (d_nat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        rw [eq_div_iff hd_ne]
        calc q_rat * (d_nat : ℚ) = (q_rat * (q_rat.den : ℚ)) * (p.den : ℚ) := by dsimp [d_nat]; push_cast; ring
          _ = (q_rat.num : ℚ) * (p.den : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = (b_int : ℚ) := by dsimp [b_int]; push_cast; ring
      let A' : Matrix (Fin 2) (Fin 2) ℚ := ![![(a_nat : ℚ), (b_int : ℚ)], ![0, (d_nat : ℚ)]]
      have hA'det : 0 < A'.det := by
        rw [Matrix.det_fin_two]; simp only [A', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
        exact mul_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hd_pos)
      have hτj_A' : τ j = mobiusAct A' (τ i) := by
        rw [hτj_lin, hp_eq, hq_eq]
        unfold mobiusAct
        simp only [A', Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_zero, zero_mul, zero_add]
        have hdC : (d_nat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        push_cast; field_simp [hdC]
      -- Apply Main1PaperEngine to ![τ i] and ![theta * τ i] to get AlgIndepQbar ![π, τ i, q(τ i), E₄, E₆]
      have hLI1 : LinearIndependent ℚ (Fin.cons (1 : ℂ)
          (fun ν : Fin 1 => (![theta * τ i] : Fin 1 → ℂ) ν / theta)) := by
        have hfun : (fun ν : Fin 1 => (![theta * τ i] : Fin 1 → ℂ) ν / theta) = ![τ i] := by
          ext ν; fin_cases ν; simp [mul_div_cancel_left₀ _ theta_ne_zero]
        rw [hfun]; exact linearIndependent_one_inH (hτH i)
      have hfull := E.full_rank_trdeg ![τ i] ![theta * τ i] (fun a => by fin_cases a; exact hτH i) hLI1
      have hm1 : countNonCMOrbits (![τ i] : Fin 1 → ℂ) = 1 :=
        countNonCMOrbits_of_distinct ![τ i] (fun a => by fin_cases a; exact hτH i)
          (fun a => by fin_cases a; exact hNonCM i)
          (fun a b hne => by fin_cases a; fin_cases b; exact absurd rfl hne)
      rw [hm1, countCMFields_eq_zero_of_nonCM ![τ i] (fun a => by fin_cases a; exact hNonCM i)] at hfull
      let f5 : Fin 5 → ℂ := ![(Real.pi : ℂ), τ i, qNome (τ i), M.E4 (τ i), M.E6 (τ i)]
      have hInd5 : AlgIndepQbar f5 := by
        apply algIndepQbar_of_isAlg_le_trdeg f5 (S := fullRankGenSet M.E2 M.E4 M.E6 ![τ i] ![theta * τ i])
        · intro x hx
          have hπ_in : (Real.pi : ℂ) ∈ Set.range f5 := ⟨0, rfl⟩
          have hθ_alg : IsAlgOverQbar (Set.range f5) theta :=
            isAlgOverQbar_of_mem (theta_mem_adjoin_pi hπ_in)
          unfold fullRankGenSet at hx
          rcases hx with rfl | hx_union
          · exact isAlgOverQbar_of_mem_set hπ_in
          · rcases hx_union with hx_mod | hx_tor
            · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
              fin_cases a
              rcases ha with rfl | rfl | rfl | rfl
              · exact isAlgOverQbar_of_mem_set ⟨1, rfl⟩
              · exact isAlgOverQbar_mono (by intro y hy; rcases hy with rfl | rfl; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩)
                  (hE2Alg i)
              · exact isAlgOverQbar_of_mem_set ⟨3, rfl⟩
              · exact isAlgOverQbar_of_mem_set ⟨4, rfl⟩
            · rcases Set.mem_iUnion.mp hx_tor with ⟨a, ha⟩
              fin_cases a
              rcases ha with rfl | rfl
              · exact hθ_alg.mul (isAlgOverQbar_of_mem_set ⟨1, rfl⟩)
              · exact isAlgOverQbar_of_mem_set ⟨2, rfl⟩
        · simpa using hfull
      have hInd4 : AlgIndepQbar ![τ i, qNome (τ i), M.E4 (τ i), M.E6 (τ i)] := by
        let emb : Fin 4 → Fin 5 := ![1, 2, 3, 4]
        have hinj : Function.Injective emb := by intro a b hab; fin_cases a <;> fin_cases b <;> simp [emb] at hab ⊢
        have hcomp : f5 ∘ emb = ![τ i, qNome (τ i), M.E4 (τ i), M.E6 (τ i)] := by
          ext k; fin_cases k <;> rfl
        rw [← hcomp]
        exact hInd5.comp emb hinj
      -- Show F := FMVal M.E2 A' (τ i) is algebraic over {τ i, qNome (τ i)}
      have hτj_alg : IsAlgOverQbar {τ i, qNome (τ i)} (τ j) := by
        rw [hτj_lin]
        exact ((isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar p)).mul (isAlgOverQbar_of_mem_set (by simp))).add
          (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar q_rat))
      have hqj_alg : IsAlgOverQbar {τ i, qNome (τ i)} (qNome (τ j)) := by
        have hpow : qNome (τ j) ^ d_nat = qNome (τ i) ^ a_nat := by
          unfold qNome
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          have harg : (d_nat : ℂ) * (theta * τ j) = (a_nat : ℂ) * (theta * τ i) + (b_int : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hτj_lin, hp_eq, hq_eq]
            have hdC : (d_nat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
            unfold theta; push_cast; field_simp [hdC]
          rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨b_int, rfl⟩, mul_one]
        exact isAlgOverQbar_of_pow_eq (Nat.ne_of_gt hd_pos) hpow
          ((isAlgOverQbar_of_mem_set (by simp)).pow a_nat)
      have hE2j_alg : IsAlgOverQbar {τ i, qNome (τ i)} (M.E2 (τ j)) := by
        refine isAlgOverQbar_trans (fun y hy => ?_) (hE2Alg j)
        rcases hy with rfl | rfl
        · exact hτj_alg
        · exact hqj_alg
      let F : ℂ := FMVal M.E2 A' (τ i)
      have hF_eq : F = ((a_nat : ℂ) / (d_nat : ℂ)) * M.E2 (τ j) - M.E2 (τ i) := by
        dsimp [F]; unfold FMVal
        rw [← hτj_A']
        have hdet_eq : (A'.det : ℂ) = (a_nat : ℂ) * (d_nat : ℂ) := by
          rw [Matrix.det_fin_two]; simp only [A', Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
        rw [hdet_eq]
        simp only [A', Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_zero, zero_mul,
          zero_add, mul_zero, zero_div, sub_zero, Rat.cast_natCast]
        have hdC : (d_nat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        field_simp [hdC]
      have hF_alg : IsAlgOverQbar {τ i, qNome (τ i)} F := by
        rw [hF_eq, div_eq_mul_inv]
        exact (((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar a_nat)).mul
          (isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar d_nat)).inv).mul hE2j_alg).sub (hE2Alg i)
      -- E₄(τ i), E₆(τ i) are algebraically independent over KF := Qbar(τ i, q(τ i), F)
      have hInd_KF := algIndep_over_KF_of_four hInd4 hF_alg
      let KF := IntermediateField.adjoin Qbar ({τ i, qNome (τ i), F} : Set ℂ)
      let FK : KF := ⟨F, IntermediateField.subset_adjoin Qbar _ (by simp)⟩
      rcases L62.FM_monic_poly A' hA'det with ⟨D, e, hD, he0, hroot, hvanish⟩
      let ι : Qbar →+* KF := algebraMap Qbar KF
      let Q : MvPolynomial (Fin 2) KF :=
        MvPolynomial.C (FK ^ D) +
          ∑ k ∈ Finset.Icc 1 D,
            MvPolynomial.C (((-1 : KF) ^ k) * (FK ^ (D - k))) * MvPolynomial.map ι (e k)
      have hQ_eval : MvPolynomial.aeval (R := KF) ![M.E4 (τ i), M.E6 (τ i)] Q = 0 := by
        simp only [Q, map_add, MvPolynomial.aeval_C, map_sum, map_mul]
        have h1 : ∀ k ∈ Finset.Icc 1 D,
            (algebraMap KF ℂ) ((-1 : KF) ^ k * FK ^ (D - k)) *
              (MvPolynomial.aeval (R := KF) ![M.E4 (τ i), M.E6 (τ i)]) (MvPolynomial.map ι (e k)) =
            (-1 : ℂ) ^ k * (MvPolynomial.aeval (R := Qbar) ![M.E4 (τ i), M.E6 (τ i)]) (e k) *
              F ^ (D - k) := by
          intro k _
          rw [MvPolynomial.aeval_map_algebraMap]
          simp only [map_mul, map_pow, map_neg, map_one]
          change (-1 : ℂ) ^ k * F ^ (D - k) * _ = _
          ring
        have hsum_eq : ∑ k ∈ Finset.Icc 1 D,
            (algebraMap KF ℂ) ((-1 : KF) ^ k) * (algebraMap KF ℂ) (FK ^ (D - k)) *
              (MvPolynomial.aeval (R := KF) ![M.E4 (τ i), M.E6 (τ i)]) (MvPolynomial.map ι (e k)) =
            ∑ k ∈ Finset.Icc 1 D,
              (-1 : ℂ) ^ k * (MvPolynomial.aeval (R := Qbar) ![M.E4 (τ i), M.E6 (τ i)]) (e k) *
                F ^ (D - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← map_mul]; exact h1 k hk
        rw [hsum_eq]
        simpa [FK, F] using hroot (τ i) (hτH i)
      have hQ_zero : Q = 0 := algebraicIndependent_iff.mp hInd_KF Q hQ_eval
      -- Evaluate Q at (0, 0) to get F = 0
      have hFK_zero : FK = 0 := by
        have h0 := congr_arg (MvPolynomial.eval ![(0 : KF), 0]) hQ_zero
        simp only [Q, map_add, MvPolynomial.eval_C, map_sum, map_mul, map_zero] at h0
        have heval_map0 : ∀ p : MvPolynomial (Fin 2) Qbar,
            MvPolynomial.eval ![(0 : KF), 0] (MvPolynomial.map ι p) =
              ι (MvPolynomial.eval ![(0 : Qbar), 0] p) := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add r s hr hs => simp [hr, hs]
          | mul_X r idx hr => fin_cases idx <;> simp [hr]
        have hsum0 : ∑ k ∈ Finset.Icc 1 D,
            (-1 : KF) ^ k * FK ^ (D - k) * MvPolynomial.eval ![(0 : KF), 0] (MvPolynomial.map ι (e k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have h1 := (Finset.mem_Icc.mp hk).1
          have h2 := (Finset.mem_Icc.mp hk).2
          rw [heval_map0 (e k), he0 k h1 h2, map_zero, mul_zero]
        rw [hsum0, add_zero] at h0
        by_contra hne
        exact pow_ne_zero D hne h0
      -- Substitute FK = 0 back into Q = 0 to force e D = 0
      have heD_zero : e D = 0 := by
        have hD_mem : D ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hD, le_rfl⟩
        have hQ_simp : Q = MvPolynomial.C ((-1 : KF) ^ D) * MvPolynomial.map ι (e D) := by
          dsimp [Q]
          rw [hFK_zero, zero_pow (Nat.ne_of_gt hD), map_zero, zero_add]
          rw [Finset.sum_eq_single D]
          · simp
          · intro k hk hkD
            have hk_lt : k < D := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkD
            have hsub_ne : D - k ≠ 0 := by omega
            rw [zero_pow hsub_ne, mul_zero, map_zero, zero_mul]
          · intro h; exact absurd hD_mem h
        rw [hQ_simp] at hQ_zero
        have hsign : (MvPolynomial.C ((-1 : KF) ^ D) : MvPolynomial (Fin 2) KF) ≠ 0 := by
          rw [ne_eq, MvPolynomial.C_eq_zero]; exact pow_ne_zero D (by norm_num)
        have hmap0 : MvPolynomial.map ι (e D) = 0 := (mul_eq_zero.mp hQ_zero).resolve_left hsign
        exact MvPolynomial.map_injective ι ι.injective (by simpa using hmap0)
      rcases hvanish a_nat d_nat b_int ha_pos hd_pos rfl heD_zero with ⟨had, hdb⟩
      rcases hdb with ⟨k_int, hk_eq⟩
      apply hModZ j i hij.symm k_int
      rw [hτj_lin, hp_eq, hq_eq, had, hk_eq]
      have hdC : (d_nat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      push_cast; field_simp [hdC]; ring
  -- Step 4: Simultaneous 4m + 1 independence and automatic r = m
  rcases exists_rat_basis_mod_one τ with ⟨r, τSub, hLI_sub, hSub_range, hSub_span⟩
  have hLI_ζ : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν : Fin r => (theta * τSub ν) / theta)) := by
    have hfun : (fun ν : Fin r => (theta * τSub ν) / theta) = τSub := by
      ext ν; simp [mul_div_cancel_left₀ _ theta_ne_zero]
    rw [hfun]; exact hLI_sub
  have hfull_r := E.full_rank_trdeg τ (fun ν => theta * τSub ν) hτH hLI_ζ
  rw [countNonCMOrbits_of_distinct τ hτH hNonCM hNonIso, countCMFields_eq_zero_of_nonCM τ hNonCM,
    add_zero] at hfull_r
  let fR := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (Sum.elim (fun ν : Fin r => qNome (τSub ν))
      (fun p : Fin m × Fin 3 =>
        match p.2 with
        | ⟨0, _⟩ => τ p.1
        | ⟨1, _⟩ => M.E4 (τ p.1)
        | ⟨2, _⟩ => M.E6 (τ p.1)))
  have hInd_r : AlgIndepQbar fR := by
    apply algIndepQbar_of_isAlg_le_trdeg fR (S := fullRankGenSet M.E2 M.E4 M.E6 τ (fun ν => theta * τSub ν))
    · intro x hx
      have hπ_in : (Real.pi : ℂ) ∈ Set.range fR := ⟨Sum.inl (), rfl⟩
      have hθ_alg : IsAlgOverQbar (Set.range fR) theta :=
        isAlgOverQbar_of_mem (theta_mem_adjoin_pi hπ_in)
      have hq_alg : ∀ i : Fin m, IsAlgOverQbar (Set.range fR) (qNome (τ i)) := fun i =>
        isAlgOverQbar_mono (by rintro y ⟨ν, rfl⟩; exact ⟨Sum.inr (Sum.inl ν), rfl⟩)
          (qNome_isAlgOverQbar_of_span τSub (hSub_span i))
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set hπ_in
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨i, hi⟩
          rcases hi with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨0, by omega⟩)), rfl⟩
          · refine isAlgOverQbar_trans (fun y hy => ?_) (hE2Alg i)
            rcases hy with rfl | rfl
            · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨0, by omega⟩)), rfl⟩
            · exact hq_alg i
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨1, by omega⟩)), rfl⟩
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨2, by omega⟩)), rfl⟩
        · rcases Set.mem_iUnion.mp hx_tor with ⟨ν, hν⟩
          rcases hν with rfl | rfl
          · dsimp only
            rcases hSub_range ⟨ν, rfl⟩ with ⟨i, hi⟩
            rw [← hi]
            exact hθ_alg.mul (isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨0, by omega⟩)), rfl⟩)
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inl ν), rfl⟩
    · have hcard : Cardinal.mk (Unit ⊕ Fin r ⊕ (Fin m × Fin 3)) =
          ((3 * m + 1 + r : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
        congr 1; omega
      rw [hcard]; exact hfull_r
  -- Restrict to τ : Fin m → ℂ to deduce AlgIndepQbar τ and hence LinearIndependent ℚ (Fin.cons 1 τ)
  have hτ_ind : AlgIndepQbar τ := by
    let emb : Fin m → Unit ⊕ Fin r ⊕ (Fin m × Fin 3) := fun i => Sum.inr (Sum.inr (i, ⟨0, by omega⟩))
    have hinj : Function.Injective emb := by
      intro a b hab
      have := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hab))
      exact this.1
    exact hInd_r.comp emb hinj
  have hLI_full : LinearIndependent ℚ (Fin.cons (1 : ℂ) τ) :=
    linearIndependent_cons_one_of_algIndepQbar τ hτ_ind
  -- Now apply Main1PaperEngine with full r = m toric basis (theta * τ i)
  have hLI_ζ_full : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun i : Fin m => (theta * τ i) / theta)) := by
    have hfun : (fun i : Fin m => (theta * τ i) / theta) = τ := by
      ext i; simp [mul_div_cancel_left₀ _ theta_ne_zero]
    rw [hfun]; exact hLI_full
  have hfull_m := E.full_rank_trdeg τ (fun i => theta * τ i) hτH hLI_ζ_full
  rw [countNonCMOrbits_of_distinct τ hτH hNonCM hNonIso, countCMFields_eq_zero_of_nonCM τ hNonCM,
    add_zero] at hfull_m
  let fFull := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (fun p : Fin m × Fin 4 =>
      match p.2 with
      | ⟨0, _⟩ => τ p.1
      | ⟨1, _⟩ => qNome (τ p.1)
      | ⟨2, _⟩ => M.E4 (τ p.1)
      | ⟨3, _⟩ => M.E6 (τ p.1))
  have hInd_full : AlgIndepQbar fFull := by
    apply algIndepQbar_of_isAlg_le_trdeg fFull (S := fullRankGenSet M.E2 M.E4 M.E6 τ (fun i => theta * τ i))
    · intro x hx
      have hπ_in : (Real.pi : ℂ) ∈ Set.range fFull := ⟨Sum.inl (), rfl⟩
      have hθ_alg : IsAlgOverQbar (Set.range fFull) theta :=
        isAlgOverQbar_of_mem (theta_mem_adjoin_pi hπ_in)
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set hπ_in
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨i, hi⟩
          rcases hi with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨0, by omega⟩), rfl⟩
          · refine isAlgOverQbar_mono ?_ (hE2Alg i)
            intro y hy; rcases hy with rfl | rfl
            · exact ⟨Sum.inr (i, ⟨0, by omega⟩), rfl⟩
            · exact ⟨Sum.inr (i, ⟨1, by omega⟩), rfl⟩
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨2, by omega⟩), rfl⟩
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨3, by omega⟩), rfl⟩
        · rcases Set.mem_iUnion.mp hx_tor with ⟨i, hi⟩
          rcases hi with rfl | rfl
          · exact hθ_alg.mul (isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨0, by omega⟩), rfl⟩)
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨1, by omega⟩), rfl⟩
    · have hcard : Cardinal.mk (Unit ⊕ (Fin m × Fin 4)) = ((3 * m + 1 + m : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
        congr 1; omega
      rw [hcard]; exact hfull_m
  exact ⟨hNonCM, hNonIso, hLI_full, hInd_full⟩

/-! ## Corollary 1.6: Simultaneous independence at zeros of `E₂` distinct modulo `ℤ` -/

lemma cor_1_6_e2_zeros_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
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
        | ⟨3, _⟩ => M.j' (ρ p.1))) := by
  have hE2Alg : ∀ i, IsAlgOverQbar {ρ i, qNome (ρ i)} (M.E2 (ρ i)) := fun i => by
    rw [hZero i]; exact isAlgOverQbar_of_mem_Qbar Qbar.zero_mem
  rcases thm_1_5_main4_proof M L62 E hm ρ hρH hModZ hE2Alg with ⟨hNonCM, hNonIso, hLI, hIndE⟩
  let fE := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (fun p : Fin m × Fin 4 =>
      match p.2 with
      | ⟨0, _⟩ => ρ p.1
      | ⟨1, _⟩ => qNome (ρ p.1)
      | ⟨2, _⟩ => M.E4 (ρ p.1)
      | ⟨3, _⟩ => M.E6 (ρ p.1))
  let fJ := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (fun p : Fin m × Fin 4 =>
      match p.2 with
      | ⟨0, _⟩ => ρ p.1
      | ⟨1, _⟩ => qNome (ρ p.1)
      | ⟨2, _⟩ => M.j (ρ p.1)
      | ⟨3, _⟩ => M.j' (ρ p.1))
  have hIndJ : AlgIndepQbar fJ := by
    apply algIndepQbar_of_isAlg_le_trdeg fJ (S := Set.range fE)
    · rintro x ⟨idx, rfl⟩
      set K := IntermediateField.adjoin Qbar (Set.range fJ)
      have hπK : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨Sum.inl (), rfl⟩
      have hθK : theta ∈ K := theta_mem_adjoin_pi ⟨Sum.inl (), rfl⟩
      rcases idx with ⟨⟩ | ⟨i, c⟩
      · exact isAlgOverQbar_of_mem hπK
      · fin_cases c
        · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨0, by omega⟩), rfl⟩
        · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (i, ⟨1, by omega⟩), rfl⟩
        · -- E₄(ρ i) from j(ρ i), j'(ρ i), θ
          have hjne := M.nonCM_j_ne (ρ i) (hρH i) (hNonCM i)
          have hram := lem_6_1_ramanujan_proof M (ρ i) (hρH i) hjne.1 hjne.2
          have hθE4 := hram.2.2.2.2.1
          have hjK : M.j (ρ i) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨Sum.inr (i, ⟨2, by omega⟩), rfl⟩
          have hj'K : M.j' (ρ i) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨Sum.inr (i, ⟨3, by omega⟩), rfl⟩
          have hμK : -M.j' (ρ i) / M.j (ρ i) ∈ K := K.div_mem (K.neg_mem hj'K) hjK
          have hE4eq : M.E4 (ρ i) = ((-M.j' (ρ i) / M.j (ρ i)) ^ 2 * M.j (ρ i) / (M.j (ρ i) - 1728)) / theta ^ 2 := by
            rw [← hθE4]; field_simp [theta_ne_zero]
          change IsAlgOverQbar (Set.range fJ) (M.E4 (ρ i))
          rw [hE4eq]
          exact isAlgOverQbar_of_mem (K.div_mem (K.div_mem (K.mul_mem (K.pow_mem hμK 2) hjK)
            (K.sub_mem hjK (K.natCast_mem 1728))) (K.pow_mem hθK 2))
        · -- E₆(ρ i) from j(ρ i), j'(ρ i), θ
          have hjne := M.nonCM_j_ne (ρ i) (hρH i) (hNonCM i)
          have hram := lem_6_1_ramanujan_proof M (ρ i) (hρH i) hjne.1 hjne.2
          have hθE4 := hram.2.2.2.2.1
          have hθE6 := hram.2.2.2.2.2.1
          have hjK : M.j (ρ i) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨Sum.inr (i, ⟨2, by omega⟩), rfl⟩
          have hj'K : M.j' (ρ i) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨Sum.inr (i, ⟨3, by omega⟩), rfl⟩
          have hμK : -M.j' (ρ i) / M.j (ρ i) ∈ K := K.div_mem (K.neg_mem hj'K) hjK
          have hθE4K : theta ^ 2 * M.E4 (ρ i) ∈ K := by
            rw [hθE4]
            exact K.div_mem (K.mul_mem (K.pow_mem hμK 2) hjK) (K.sub_mem hjK (K.natCast_mem 1728))
          have hE6eq : M.E6 (ρ i) = ((-M.j' (ρ i) / M.j (ρ i)) * (theta ^ 2 * M.E4 (ρ i))) / theta ^ 3 := by
            rw [← hθE6]; field_simp [theta_ne_zero]
          change IsAlgOverQbar (Set.range fJ) (M.E6 (ρ i))
          rw [hE6eq]
          exact isAlgOverQbar_of_mem (K.div_mem (K.mul_mem hμK hθE4K) (K.pow_mem hθK 3))
    · rw [trdegQbar_range_eq_of_algIndep fE hIndE]
  exact ⟨hNonCM, hNonIso, hLI, hIndE, hIndJ⟩

/-! ## Remark 6.4: Sebbar's Conjecture 13.2 -/

lemma rem_6_4_sebbar_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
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
      trdegQbar {(Real.pi : ℂ), ρ, qNome ρ, M.j ρ} = 4) := by
  constructor
  · intro τ lam ω₁ ω₂ η₁ η₂ κ hH hNonCM hlam0 hlam1 hjlam hω₁ hτ hκ hLeg hg2 hg3 hη1 _
    let Fset : Set ℂ := {τ, qNome τ, M.j τ, ω₁, ω₂, η₁, η₂}
    let Fκ : Set ℂ := insert κ Fset
    -- Apply Main1PaperEngine to ![τ] and ![theta * τ] (m = 1, c = 0, r = 1 -> trdeg ≥ 5)
    have hLI1 : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν : Fin 1 => (![theta * τ] : Fin 1 → ℂ) ν / theta)) := by
      have hfun : (fun ν : Fin 1 => (![theta * τ] : Fin 1 → ℂ) ν / theta) = ![τ] := by
        ext ν; fin_cases ν; simp [mul_div_cancel_left₀ _ theta_ne_zero]
      rw [hfun]; exact linearIndependent_one_inH hH
    have hfull := E.full_rank_trdeg ![τ] ![theta * τ] (fun a => by fin_cases a; exact hH) hLI1
    have hm1 : countNonCMOrbits (![τ] : Fin 1 → ℂ) = 1 :=
      countNonCMOrbits_of_distinct ![τ] (fun a => by fin_cases a; exact hH)
        (fun a => by fin_cases a; exact hNonCM)
        (fun a b hne => by fin_cases a; fin_cases b; exact absurd rfl hne)
    rw [hm1, countCMFields_eq_zero_of_nonCM ![τ] (fun a => by fin_cases a; exact hNonCM)] at hfull
    -- Show lam is algebraic over Fκ via 256 * (lam^2 - lam + 1)^3 - j(τ) * lam^2 * (lam - 1)^2 = 0
    have hlam_alg : IsAlgOverQbar Fκ lam := by
      set K := IntermediateField.adjoin Qbar Fκ
      have hjK : M.j τ ∈ K := IntermediateField.subset_adjoin Qbar Fκ (by simp [Fκ, Fset])
      let P : Polynomial K :=
        Polynomial.C (256 : K) * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C ⟨M.j τ, hjK⟩ * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2
      refine ⟨P, ?_, ?_⟩
      · intro h0
        have hc := congr_arg (fun f => Polynomial.eval 0 f) h0
        simp [P] at hc
      · have hδ : deltaLeg lam = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
          unfold deltaLeg g2Leg g3Leg; ring
        have hδ_ne : deltaLeg lam ≠ 0 := by
          rw [hδ]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam0))
            (pow_ne_zero 2 (sub_ne_zero.mpr hlam1))
        have hnum : 256 * (lam ^ 2 - lam + 1) ^ 3 = M.j τ * (lam ^ 2 * (lam - 1) ^ 2) := by
          have hj' : 1728 * g2Leg lam ^ 3 / deltaLeg lam = M.j τ := hjlam
          rw [div_eq_iff hδ_ne] at hj'
          rw [hδ] at hj'
          unfold g2Leg at hj'
          linear_combination (1 / 16 : ℂ) * hj'
        simp only [P, map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
          Polynomial.aeval_X]
        change 256 * (lam ^ 2 - lam + 1) ^ 3 - M.j τ * lam ^ 2 * (lam - 1) ^ 2 = 0
        linear_combination hnum
    have hθ_Fκ : IsAlgOverQbar Fκ theta := by
      rw [← hLeg]
      apply isAlgOverQbar_of_mem
      set K := IntermediateField.adjoin Qbar Fκ
      exact K.sub_mem
        (K.mul_mem (IntermediateField.subset_adjoin Qbar Fκ (by simp [Fκ, Fset]))
          (IntermediateField.subset_adjoin Qbar Fκ (by simp [Fκ, Fset])))
        (K.mul_mem (IntermediateField.subset_adjoin Qbar Fκ (by simp [Fκ, Fset]))
          (IntermediateField.subset_adjoin Qbar Fκ (by simp [Fκ, Fset])))
    have hπ_Fκ : IsAlgOverQbar Fκ (Real.pi : ℂ) := by
      have hπeq : (Real.pi : ℂ) = theta * (2 * Complex.I)⁻¹ := by
        unfold theta; field_simp [Complex.I_ne_zero]
      rw [hπeq]
      exact hθ_Fκ.mul (isAlgOverQbar_of_mem_Qbar (Qbar.mul_mem (nat_mem_Qbar 2) I_mem_Qbar)).inv
    have hE2_Fκ : IsAlgOverQbar Fκ (M.E2 τ) := by
      have hEq : M.E2 τ = -(12 * ω₁ * η₁) / theta ^ 2 := by
        have h1 := congr_arg (κ * ·) hη1
        rw [mul_inv_cancel_left₀ hκ] at h1
        have h2 : η₁ = -(theta ^ 2 / (12 * ω₁)) * M.E2 τ := by
          rw [h1]; field_simp [hκ, hω₁]
        rw [h2]; field_simp [theta_ne_zero, hω₁]
      rw [hEq, div_eq_mul_inv]
      exact ((((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)).mul
        (isAlgOverQbar_of_mem_set (by simp [Fκ, Fset]))).mul
        (isAlgOverQbar_of_mem_set (by simp [Fκ, Fset]))).neg).mul (hθ_Fκ.pow 2).inv
    have hg2_Fκ : IsAlgOverQbar Fκ (g2Leg lam) := by
      unfold g2Leg
      have h43 : (4 / 3 : ℂ) = ((4 / 3 : ℚ) : ℂ) := by push_cast; rfl
      rw [h43]
      exact (isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (4 / 3))).mul
        (((hlam_alg.pow 2).sub hlam_alg).add isAlgebraic_one)
    have hg3_Fκ : IsAlgOverQbar Fκ (g3Leg lam) := by
      unfold g3Leg
      have h427 : (4 / 27 : ℂ) = ((4 / 27 : ℚ) : ℂ) := by push_cast; rfl
      have h2c : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
      rw [h427, h2c]
      exact (((isAlgOverQbar_of_mem_Qbar (rat_mem_Qbar (4 / 27))).mul
        (hlam_alg.sub (isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 2)))).mul
        (((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 2)).mul hlam_alg).sub isAlgebraic_one)).mul
        (hlam_alg.add isAlgebraic_one)
    have hκω₁_Fκ : IsAlgOverQbar Fκ (κ * ω₁) :=
      (isAlgOverQbar_of_mem_set (by simp [Fκ])).mul (isAlgOverQbar_of_mem_set (by simp [Fκ, Fset]))
    have hE4_Fκ : IsAlgOverQbar Fκ (M.E4 τ) := by
      have hEq : M.E4 τ = 12 * (κ * ω₁) ^ 4 * g2Leg lam / theta ^ 4 := by
        rw [hg2]; field_simp [theta_ne_zero, hκ, hω₁]
      rw [hEq, div_eq_mul_inv]
      exact (((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 12)).mul (hκω₁_Fκ.pow 4)).mul hg2_Fκ).mul
        (hθ_Fκ.pow 4).inv
    have hE6_Fκ : IsAlgOverQbar Fκ (M.E6 τ) := by
      have hEq : M.E6 τ = -(216 * (κ * ω₁) ^ 6 * g3Leg lam) / theta ^ 6 := by
        rw [hg3]; field_simp [theta_ne_zero, hκ, hω₁]
      rw [hEq, div_eq_mul_inv]
      exact ((((isAlgOverQbar_of_mem_Qbar (nat_mem_Qbar 216)).mul (hκω₁_Fκ.pow 6)).mul hg3_Fκ).neg).mul
        (hθ_Fκ.pow 6).inv
    have hfull_Fκ : ∀ x ∈ fullRankGenSet M.E2 M.E4 M.E6 ![τ] ![theta * τ], IsAlgOverQbar Fκ x := by
      intro x hx
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact hπ_Fκ
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
          fin_cases a
          rcases ha with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_set (by simp [Fκ, Fset])
          · exact hE2_Fκ
          · exact hE4_Fκ
          · exact hE6_Fκ
        · rcases Set.mem_iUnion.mp hx_tor with ⟨a, ha⟩
          fin_cases a
          rcases ha with rfl | rfl
          · exact hθ_Fκ.mul (isAlgOverQbar_of_mem_set (by simp [Fκ, Fset]))
          · change IsAlgOverQbar Fκ (qNome τ)
            exact isAlgOverQbar_of_mem_set (by simp [Fκ, Fset])
    have h5le : ((4 : ℕ) : Cardinal) + ((1 : ℕ) : Cardinal) ≤ trdegQbar Fset + ((1 : ℕ) : Cardinal) := by
      have h1 : ((5 : ℕ) : Cardinal) ≤ trdegQbar Fκ :=
        (by simpa using hfull : ((5 : ℕ) : Cardinal) ≤ _).trans (trdegQbar_le_of_isAlg hfull_Fκ)
      have h2 : trdegQbar Fκ ≤ trdegQbar Fset + 1 := trdegQbar_insert_le Fset κ
      calc ((4 : ℕ) : Cardinal) + ((1 : ℕ) : Cardinal) = ((5 : ℕ) : Cardinal) := by norm_num
        _ ≤ trdegQbar Fκ := h1
        _ ≤ trdegQbar Fset + ((1 : ℕ) : Cardinal) := by simpa using h2
    exact cardinal_le_of_add_le_add_nat h5le
  · -- Part 2: At any zero ρ of E₂, trdeg_{Qbar} Qbar(π, ρ, q(ρ), j(ρ)) = 4
    intro ρ hρH hZero
    have hCor := (cor_1_6_e2_zeros_proof M L62 E Nat.one_pos ![ρ]
      (fun i => by fin_cases i; exact hρH)
      (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
      (fun i => by fin_cases i; exact hZero)).2.2.2.2
    let emb : Fin 4 → Unit ⊕ (Fin 1 × Fin 4) :=
      ![Sum.inl (), Sum.inr (0, ⟨0, by omega⟩), Sum.inr (0, ⟨1, by omega⟩), Sum.inr (0, ⟨2, by omega⟩)]
    have hinj : Function.Injective emb := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [emb] at hab ⊢
    have hInd4 : AlgIndepQbar ![(Real.pi : ℂ), ρ, qNome ρ, M.j ρ] := by
      have hcomp :
          (Sum.elim (fun _ : Unit => (Real.pi : ℂ))
            (fun p : Fin 1 × Fin 4 =>
              match p.2 with
              | ⟨0, _⟩ => ![ρ] p.1
              | ⟨1, _⟩ => qNome (![ρ] p.1)
              | ⟨2, _⟩ => M.j (![ρ] p.1)
              | ⟨3, _⟩ => M.j' (![ρ] p.1))) ∘ emb = ![(Real.pi : ℂ), ρ, qNome ρ, M.j ρ] := by
        ext k; fin_cases k <;> rfl
      rw [← hcomp]
      exact hCor.comp emb hinj
    have hrange : Set.range ![(Real.pi : ℂ), ρ, qNome ρ, M.j ρ] = {(Real.pi : ℂ), ρ, qNome ρ, M.j ρ} := by
      ext z; simp [or_assoc, or_left_comm, or_comm]
    rw [← hrange, trdegQbar_range_eq_of_algIndep _ hInd4]
    simp

end ModularSchanuel.Proofs
