/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Transcendence Degree and Algebraic Closure Toolkit over `Qbar`

Reusable lemmas for `Qbar`, `trdegQbar`, `AlgIndepQbar`, `IsAlgOverQbar`, `SameAlgClosureQbar`,
and `IsIsogenous`, supporting both Sections 2--5 and Section 6 proofs.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.TrdegLib

open ModularSchanuel Set

/-! ## Basic constants and `Qbar` membership -/

lemma pi_ne_zero_c : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

lemma theta_ne_zero : theta ≠ 0 := by
  unfold theta
  exact mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero_c) Complex.I_ne_zero

lemma I_mem_Qbar : Complex.I ∈ Qbar := by
  change IsAlgebraic ℚ Complex.I
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_one] at h0
  · simp [Complex.I_sq]

lemma sqrt3_mem_Qbar : (Real.sqrt 3 : ℂ) ∈ Qbar := by
  change IsAlgebraic ℚ (Real.sqrt 3 : ℂ)
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun p => Polynomial.coeff p 2) h
    simp at h0
  · simp [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma rat_mem_Qbar (q : ℚ) : (q : ℂ) ∈ Qbar :=
  Qbar.algebraMap_mem q

lemma int_mem_Qbar (n : ℤ) : (n : ℂ) ∈ Qbar := by
  rw [show (n : ℂ) = ((n : ℚ) : ℂ) by push_cast; rfl]
  exact rat_mem_Qbar n

lemma nat_mem_Qbar (n : ℕ) : (n : ℂ) ∈ Qbar := by
  rw [show (n : ℂ) = ((n : ℚ) : ℂ) by push_cast; rfl]
  exact rat_mem_Qbar n

/-! ## Algebraic closure subfield and fraction-subfield helpers -/

/-- The intermediate field of elements of `E` algebraic over `K`. -/
def algClosureIn {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) : IntermediateField F E where
  carrier := {z : E | IsAlgebraic K z}
  mul_mem' := fun ha hb => ha.mul hb
  one_mem' := isAlgebraic_one
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := isAlgebraic_zero
  algebraMap_mem' := fun c => isAlgebraic_algebraMap (algebraMap F K c)
  inv_mem' := fun _ ha => ha.inv

/-- The intermediate field of fractions of a subalgebra `A ⊆ E`. -/
def fracSubfield {F E : Type*} [Field F] [Field E] [Algebra F E]
    (A : Subalgebra F E) : IntermediateField F E where
  carrier := {x : E | ∃ a b : A, (b : E) ≠ 0 ∧ (b : E) * x = (a : E)}
  mul_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    push_cast
    linear_combination (b₂ : E) * y * h₁ + (a₁ : E) * h₂
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    push_cast
    linear_combination (b₂ : E) * h₁ + (b₁ : E) * h₂
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  algebraMap_mem' := fun c => ⟨algebraMap F A c, 1, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro x ⟨a, b, hb, h⟩
    by_cases hx : x = 0
    · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
    · have ha : (a : E) ≠ 0 := by
        intro ha0; rw [ha0] at h
        exact mul_ne_zero hb hx h
      refine ⟨b, a, ha, ?_⟩
      calc (a : E) * x⁻¹ = (b : E) * x * x⁻¹ := by rw [← h]
        _ = (b : E) := mul_inv_cancel_right₀ hx (b : E)

lemma isAlgOverQbar_of_mem {S : Set ℂ} {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin Qbar S) : IsAlgOverQbar S z :=
  isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin Qbar S)

lemma isAlgOverQbar_of_mem_set {S : Set ℂ} {z : ℂ} (hz : z ∈ S) : IsAlgOverQbar S z :=
  isAlgOverQbar_of_mem (IntermediateField.subset_adjoin Qbar S hz)

lemma isAlgOverQbar_of_mem_Qbar {S : Set ℂ} {z : ℂ} (hz : z ∈ Qbar) : IsAlgOverQbar S z :=
  isAlgOverQbar_of_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin Qbar S) ⟨z, hz⟩)

lemma isAlgOverQbar_mono {S T : Set ℂ} (hST : S ⊆ T) {z : ℂ}
    (hz : IsAlgOverQbar S z) : IsAlgOverQbar T z := by
  have hle : IntermediateField.adjoin Qbar S ≤ IntermediateField.adjoin Qbar T :=
    IntermediateField.adjoin.mono Qbar S T hST
  let _ : Algebra (IntermediateField.adjoin Qbar S) (IntermediateField.adjoin Qbar T) :=
    (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower (IntermediateField.adjoin Qbar S) (IntermediateField.adjoin Qbar T) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hz.tower_top _

lemma isAlgebraic_adjoin_of_forall {S T : Set ℂ}
    (hST : ∀ x ∈ S, IsAlgOverQbar T x) :
    let KT := IntermediateField.adjoin Qbar T
    let KST := IntermediateField.adjoin Qbar (S ∪ T)
    let _ : Algebra KT KST :=
      (IntermediateField.inclusion (IntermediateField.adjoin.mono Qbar T (S ∪ T) subset_union_right)).toAlgebra
    Algebra.IsAlgebraic KT KST := by
  intro KT KST
  let _ : Algebra KT KST :=
    (IntermediateField.inclusion (IntermediateField.adjoin.mono Qbar T (S ∪ T) subset_union_right)).toAlgebra
  have _ : IsScalarTower KT KST ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hle : KST ≤ algClosureIn KT := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hxS | hxT)
    · exact hST x hxS
    · exact isAlgOverQbar_of_mem_set hxT
  constructor
  intro ⟨w, hw⟩
  exact (isAlgebraic_algebraMap_iff (algebraMap KST ℂ).injective).mp (hle hw)

lemma isAlgOverQbar_trans {S T : Set ℂ}
    (hST : ∀ x ∈ S, IsAlgOverQbar T x) {z : ℂ} (hz : IsAlgOverQbar S z) :
    IsAlgOverQbar T z := by
  let KT := IntermediateField.adjoin Qbar T
  let KST := IntermediateField.adjoin Qbar (S ∪ T)
  let _ : Algebra KT KST :=
    (IntermediateField.inclusion (IntermediateField.adjoin.mono Qbar T (S ∪ T) subset_union_right)).toAlgebra
  have _ : IsScalarTower KT KST ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.IsAlgebraic KT KST := isAlgebraic_adjoin_of_forall hST
  have hz_KST : IsAlgebraic KST z := isAlgOverQbar_mono subset_union_left hz
  exact hz_KST.restrictScalars KT

lemma isAlgOverQbar_of_pow_eq {S : Set ℂ} {z w : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hpow : z ^ n = w) (hw : IsAlgOverQbar S w) : IsAlgOverQbar S z := by
  let K := IntermediateField.adjoin Qbar S
  have hle : IntermediateField.adjoin Qbar (insert w S) ≤ algClosureIn K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hxS)
    · exact hw
    · exact isAlgOverQbar_of_mem_set hxS
  have hS_le : K ≤ IntermediateField.adjoin Qbar (insert w S) :=
    IntermediateField.adjoin.mono Qbar S (insert w S) (subset_insert w S)
  let K1 := IntermediateField.adjoin Qbar (insert w S)
  let _ : Algebra K K1 := (IntermediateField.inclusion hS_le).toAlgebra
  have _ : IsScalarTower K K1 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.IsAlgebraic K K1 := ⟨fun ⟨y, hy⟩ =>
    (isAlgebraic_algebraMap_iff (algebraMap K1 ℂ).injective).mp (hle hy)⟩
  have hwK1 : w ∈ K1 := IntermediateField.subset_adjoin Qbar (insert w S) (mem_insert w S)
  have hz_K1 : IsAlgebraic K1 z := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (⟨w, hwK1⟩ : K1), ?_, ?_⟩
    · intro h
      have hc := congr_arg (fun p => Polynomial.coeff p n) h
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hn] at hc
    · simp [hpow]
  exact hz_K1.restrictScalars K

lemma isAlgOverQbar_of_quad {S : Set ℂ} {z a b c : ℂ}
    (ha0 : a ≠ 0) (ha : IsAlgOverQbar S a) (hb : IsAlgOverQbar S b) (hc : IsAlgOverQbar S c)
    (heq : a * z ^ 2 + b * z + c = 0) : IsAlgOverQbar S z := by
  let K := IntermediateField.adjoin Qbar S
  let T : Set ℂ := {a, b, c} ∪ S
  let L := IntermediateField.adjoin Qbar T
  have hS_le : K ≤ L := IntermediateField.adjoin.mono Qbar S T subset_union_right
  let _ : Algebra K L := (IntermediateField.inclusion hS_le).toAlgebra
  have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hle : L ≤ algClosureIn K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x ((rfl | rfl | rfl) | hxS)
    · exact ha
    · exact hb
    · exact hc
    · exact isAlgOverQbar_of_mem_set hxS
  have _ : Algebra.IsAlgebraic K L := ⟨fun ⟨y, hy⟩ =>
    (isAlgebraic_algebraMap_iff (algebraMap L ℂ).injective).mp (hle hy)⟩
  have haL : a ∈ L := IntermediateField.subset_adjoin Qbar T (Or.inl (by simp))
  have hbL : b ∈ L := IntermediateField.subset_adjoin Qbar T (Or.inl (by simp))
  have hcL : c ∈ L := IntermediateField.subset_adjoin Qbar T (Or.inl (by simp))
  have hzL : IsAlgebraic L z := by
    refine ⟨Polynomial.C ⟨a, haL⟩ * Polynomial.X ^ 2 +
            Polynomial.C ⟨b, hbL⟩ * Polynomial.X + Polynomial.C ⟨c, hcL⟩, ?_, ?_⟩
    · intro h
      have h2 := congr_arg (fun p => Polynomial.coeff p 2) h
      simp at h2
      exact ha0 (congr_arg Subtype.val h2)
    · simp [heq]
  exact hzL.restrictScalars K

lemma isAlgOverQbar_of_poly_eval {S : Set ℂ} {z : ℂ}
    (p : Polynomial (IntermediateField.adjoin Qbar S))
    (hp : p ≠ 0) (hroot : Polynomial.aeval z p = 0) : IsAlgOverQbar S z :=
  ⟨p, hp, hroot⟩

/-! ## Fundamental `trdegQbar` lemmas -/

/-- Inside `L := IntermediateField.adjoin F S`, `L` is algebraic over `Algebra.adjoin F S'`,
where `S' : Set L` is the preimage of `S` in `L`. -/
lemma isAlgebraic_adjoin_in_intermediateField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : Set E) (S' : Set (IntermediateField.adjoin F S))
    (hS' : ∀ x (hx : x ∈ S), (⟨x, IntermediateField.subset_adjoin F S hx⟩ : IntermediateField.adjoin F S) ∈ S') :
    Algebra.IsAlgebraic (Algebra.adjoin F S') (IntermediateField.adjoin F S) := by
  let L := IntermediateField.adjoin F S
  let A' : Subalgebra F L := Algebra.adjoin F S'
  let M : IntermediateField F E := (fracSubfield A').map (IsScalarTower.toAlgHom F L E)
  have hL_le : L ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    refine ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, ?_, rfl⟩
    exact ⟨⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, Algebra.subset_adjoin (hS' x hx)⟩,
      1, one_ne_zero, by simp⟩
  constructor
  intro y
  rcases hL_le y.2 with ⟨z, hz, hzy⟩
  have hzeq : z = y := Subtype.ext hzy
  subst hzeq
  rcases hz with ⟨a, b, hb, hby⟩
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h0
    have hc1 := congr_arg (fun p => Polynomial.coeff p 1) h0
    simp at hc1
    exact hb (congr_arg Subtype.val hc1)
  · simpa [sub_eq_zero] using hby

lemma trdeg_intermediateField_adjoin_le_cardinalMk {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : Set E) :
    Algebra.trdeg F (IntermediateField.adjoin F S) ≤ Cardinal.mk S := by
  let L := IntermediateField.adjoin F S
  let f : S → L := fun x => ⟨x.1, IntermediateField.subset_adjoin F S x.2⟩
  let S' : Set L := Set.range f
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin F S') L :=
    isAlgebraic_adjoin_in_intermediateField S S' fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hle := @Algebra.IsAlgebraic.trdeg_le_cardinalMk F L _ _ _ S' _ hAlg
  exact hle.trans Cardinal.mk_range_le

lemma trdegQbar_le_cardinalMk (S : Set ℂ) : trdegQbar S ≤ Cardinal.mk S :=
  trdeg_intermediateField_adjoin_le_cardinalMk S

lemma trdegQbar_mono {S T : Set ℂ} (hST : S ⊆ T) : trdegQbar S ≤ trdegQbar T := by
  have hle : IntermediateField.adjoin Qbar S ≤ IntermediateField.adjoin Qbar T :=
    IntermediateField.adjoin.mono Qbar S T hST
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective

lemma trdegQbar_le_of_isAlg {S T : Set ℂ} (hST : ∀ x ∈ S, IsAlgOverQbar T x) :
    trdegQbar S ≤ trdegQbar T := by
  let KT := IntermediateField.adjoin Qbar T
  let KST := IntermediateField.adjoin Qbar (S ∪ T)
  have hT_le : KT ≤ KST := IntermediateField.adjoin.mono Qbar T (S ∪ T) subset_union_right
  let _ : Algebra KT KST := (IntermediateField.inclusion hT_le).toAlgebra
  have _ : IsScalarTower Qbar KT KST := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower KT KST ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.IsAlgebraic KT KST := isAlgebraic_adjoin_of_forall hST
  have h0 : Algebra.trdeg KT KST = 0 := trdeg_eq_zero
  have hadd : Algebra.trdeg Qbar KT + Algebra.trdeg KT KST = Algebra.trdeg Qbar KST :=
    trdeg_add_eq Qbar KT
  rw [h0, add_zero] at hadd
  calc trdegQbar S ≤ trdegQbar (S ∪ T) := trdegQbar_mono subset_union_left
    _ = trdegQbar T := hadd.symm

lemma trdegQbar_eq_of_sameAlgClosure {S T : Set ℂ} (h : SameAlgClosureQbar S T) :
    trdegQbar S = trdegQbar T :=
  le_antisymm
    (trdegQbar_le_of_isAlg fun x hx => (h x).mp (isAlgOverQbar_of_mem_set hx))
    (trdegQbar_le_of_isAlg fun x hx => (h x).mpr (isAlgOverQbar_of_mem_set hx))

lemma trdegQbar_union_le (S U : Set ℂ) : trdegQbar (S ∪ U) ≤ trdegQbar S + Cardinal.mk U := by
  let KS := IntermediateField.adjoin Qbar S
  let KSU := IntermediateField.adjoin Qbar (S ∪ U)
  have hS_le : KS ≤ KSU := IntermediateField.adjoin.mono Qbar S (S ∪ U) subset_union_left
  let _ : Algebra KS KSU := (IntermediateField.inclusion hS_le).toAlgebra
  have _ : IsScalarTower Qbar KS KSU := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower KS KSU ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hadd : Algebra.trdeg Qbar KS + Algebra.trdeg KS KSU = Algebra.trdeg Qbar KSU :=
    trdeg_add_eq Qbar KS
  have hU_le : Algebra.trdeg KS KSU ≤ Cardinal.mk U := by
    let g : U → KSU := fun u => ⟨u.1, IntermediateField.subset_adjoin Qbar (S ∪ U) (Or.inr u.2)⟩
    let U' : Set KSU := Set.range g
    let A' : Subalgebra KS KSU := Algebra.adjoin KS U'
    have hAlg : Algebra.IsAlgebraic A' KSU := by
      let M : IntermediateField Qbar ℂ :=
        ((fracSubfield A').restrictScalars Qbar).map (IsScalarTower.toAlgHom Qbar KSU ℂ)
      have hSU_le : KSU ≤ M := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hxS | hxU)
        · refine ⟨algebraMap KS KSU ⟨x, IntermediateField.subset_adjoin Qbar S hxS⟩, ?_, rfl⟩
          exact ⟨algebraMap KS A' ⟨x, IntermediateField.subset_adjoin Qbar S hxS⟩, 1, one_ne_zero, by simp⟩
        · refine ⟨⟨x, IntermediateField.subset_adjoin Qbar (S ∪ U) (Or.inr hxU)⟩, ?_, rfl⟩
          exact ⟨⟨⟨x, IntermediateField.subset_adjoin Qbar (S ∪ U) (Or.inr hxU)⟩,
            Algebra.subset_adjoin ⟨⟨x, hxU⟩, rfl⟩⟩, 1, one_ne_zero, by simp⟩
      constructor
      intro y
      rcases hSU_le y.2 with ⟨z, hz, hzy⟩
      have hzeq : z = y := Subtype.ext hzy
      subst hzeq
      rcases hz with ⟨a, b, hb, hby⟩
      refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
      · intro h0
        have hc1 := congr_arg (fun p => Polynomial.coeff p 1) h0
        simp at hc1
        exact hb (congr_arg Subtype.val hc1)
      · simpa [sub_eq_zero] using hby
    have hle := @Algebra.IsAlgebraic.trdeg_le_cardinalMk KS KSU _ _ _ U' _ hAlg
    exact hle.trans Cardinal.mk_range_le
  calc trdegQbar (S ∪ U) = trdegQbar S + Algebra.trdeg KS KSU := hadd.symm
    _ ≤ trdegQbar S + Cardinal.mk U := add_le_add le_rfl hU_le

lemma trdegQbar_insert_le (S : Set ℂ) (a : ℂ) : trdegQbar (insert a S) ≤ trdegQbar S + 1 := by
  have h := trdegQbar_union_le S {a}
  simpa [union_singleton] using h

lemma algIndepQbar_of_le_trdeg {ι : Type} [Finite ι] (f : ι → ℂ)
    (hle : (Cardinal.mk ι : Cardinal) ≤ trdegQbar (Set.range f)) :
    AlgIndepQbar f := by
  let L := IntermediateField.adjoin Qbar (Set.range f)
  let fL : ι → L := fun i => ⟨f i, IntermediateField.subset_adjoin Qbar (Set.range f) ⟨i, rfl⟩⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range fL)) L :=
    isAlgebraic_adjoin_in_intermediateField (Set.range f) (Set.range fL)
      (by rintro x ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hTB : IsTranscendenceBasis Qbar fL :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar fL hle
  exact hTB.1.map' (f := IsScalarTower.toAlgHom Qbar L ℂ) Subtype.val_injective

lemma algIndepQbar_of_isAlg_le_trdeg {ι : Type} [Finite ι] (f : ι → ℂ) {S : Set ℂ}
    (hAlg : ∀ x ∈ S, IsAlgOverQbar (Set.range f) x)
    (hle : (Cardinal.mk ι : Cardinal) ≤ trdegQbar S) :
    AlgIndepQbar f :=
  algIndepQbar_of_le_trdeg f (hle.trans (trdegQbar_le_of_isAlg hAlg))

lemma trdegQbar_range_eq_of_algIndep {ι : Type} [Finite ι] (f : ι → ℂ) (hf : AlgIndepQbar f) :
    trdegQbar (Set.range f) = Cardinal.mk ι := by
  apply le_antisymm
  · exact (trdegQbar_le_cardinalMk (Set.range f)).trans Cardinal.mk_range_le
  · let L := IntermediateField.adjoin Qbar (Set.range f)
    let fL : ι → L := fun i => ⟨f i, IntermediateField.subset_adjoin Qbar (Set.range f) ⟨i, rfl⟩⟩
    have hfL : AlgebraicIndependent Qbar fL :=
      hf.of_comp (IsScalarTower.toAlgHom Qbar L ℂ)
    exact hfL.cardinalMk_le_trdeg

lemma not_isAlgOverQbar_of_algIndep {ι : Type} [Finite ι] (f : ι → ℂ) (hf : AlgIndepQbar f)
    (i : ι) : ¬ IsAlgOverQbar (f '' {j | j ≠ i}) (f i) := by
  intro hAlg
  have hle : trdegQbar (Set.range f) ≤ trdegQbar (f '' {j | j ≠ i}) := by
    apply trdegQbar_le_of_isAlg
    rintro x ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact hAlg
    · exact isAlgOverQbar_of_mem_set ⟨j, hji, rfl⟩
  have h1 : trdegQbar (Set.range f) = Cardinal.mk ι := trdegQbar_range_eq_of_algIndep f hf
  have h2 : trdegQbar (f '' {j | j ≠ i}) ≤ Cardinal.mk {j : ι | j ≠ i} :=
    (trdegQbar_le_cardinalMk _).trans Cardinal.mk_image_le
  have hlt : Cardinal.mk {j : ι | j ≠ i} < Cardinal.mk ι := by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    have hcard : Fintype.card {j : ι | j ≠ i} < Fintype.card ι :=
      Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
        (by simp : i ∉ Set.range (Subtype.val : {j : ι | j ≠ i} → ι))
    simpa [Cardinal.mk_fintype] using (Nat.cast_lt (α := Cardinal.{0})).mpr hcard
  exact not_lt_of_ge (h1 ▸ hle.trans h2) hlt

lemma transcendental_of_algIndep {ι : Type} [Finite ι] (f : ι → ℂ) (hf : AlgIndepQbar f) (i : ι) :
    ¬ IsAlgebraic Qbar (f i) := by
  intro h
  have h0 : IsAlgOverQbar (f '' {j | j ≠ i}) (f i) :=
    h.tower_top (IntermediateField.adjoin Qbar (f '' {j | j ≠ i}))
  exact not_isAlgOverQbar_of_algIndep f hf i h0

/-! ## Möbius action and `IsIsogenous` equivalence on `ℍ` -/

lemma mobius_denom_ne_zero {M : Matrix (Fin 2) (Fin 2) ℚ} (hdet : 0 < M.det)
    {τ : ℂ} (hH : InH τ) : (M 1 0 : ℂ) * τ + (M 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him : ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)).im = 0 := by rw [h0]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    zero_mul, add_zero] at him
  have hc0 : M 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h1 | h2
    · exact Rat.cast_injective (α := ℝ) (by simpa using h1)
    · exfalso; unfold InH at hH; linarith
  have hd0 : M 1 1 = 0 := by
    rw [hc0] at h0
    simp only [Rat.cast_zero, zero_mul, zero_add] at h0
    exact Rat.cast_injective (α := ℂ) (by simpa using h0)
  have hdet0 : M.det = 0 := by
    rw [Matrix.det_fin_two, hc0, hd0]; ring
  linarith

lemma isIsogenous_refl (τ : ℂ) : IsIsogenous τ τ := by
  refine ⟨1, by simp, ?_⟩
  unfold mobiusAct
  simp

lemma isIsogenous_symm {τ₁ τ₂ : ℂ} (hH₁ : InH τ₁) (h : IsIsogenous τ₁ τ₂) :
    IsIsogenous τ₂ τ₁ := by
  rcases h with ⟨M, hdet, rfl⟩
  let N : Matrix (Fin 2) (Fin 2) ℚ := ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]
  have hNdet : 0 < N.det := by
    rw [Matrix.det_fin_two]
    rw [Matrix.det_fin_two] at hdet
    change 0 < M 1 1 * M 0 0 - (-M 0 1) * (-M 1 0)
    linarith
  refine ⟨N, hNdet, ?_⟩
  unfold mobiusAct
  have hden := mobius_denom_ne_zero hdet hH₁
  have hdetC : ((M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ)) ≠ 0 := by
    have h1 : (M.det : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_gt hdet)
    simpa [Matrix.det_fin_two] using h1
  set a : ℂ := (M 0 0 : ℂ)
  set b : ℂ := (M 0 1 : ℂ)
  set c : ℂ := (M 1 0 : ℂ)
  set d : ℂ := (M 1 1 : ℂ)
  have hden2 : (-c) * ((a * τ₁ + b) / (c * τ₁ + d)) + a ≠ 0 := by
    have hmul : ((-c) * ((a * τ₁ + b) / (c * τ₁ + d)) + a) * (c * τ₁ + d) = a * d - b * c := by
      have : (-c) * ((a * τ₁ + b) / (c * τ₁ + d)) * (c * τ₁ + d) = (-c) * (a * τ₁ + b) := by
        rw [mul_assoc, div_mul_cancel₀ _ hden]
      rw [add_mul, this]; ring
    intro h0
    rw [h0, zero_mul] at hmul
    exact hdetC hmul.symm
  simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_neg]
  change τ₁ = (d * ((a * τ₁ + b) / (c * τ₁ + d)) + -b) / (-c * ((a * τ₁ + b) / (c * τ₁ + d)) + a)
  rw [eq_div_iff hden2]
  apply mul_right_cancel₀ hden
  have h1 : ((-c) * ((a * τ₁ + b) / (c * τ₁ + d)) + a) * (c * τ₁ + d) = a * d - b * c := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
  have h2 : (d * ((a * τ₁ + b) / (c * τ₁ + d)) + -b) * (c * τ₁ + d) = τ₁ * (a * d - b * c) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
  rw [mul_assoc, h1, h2]

lemma isIsogenous_trans {τ₁ τ₂ τ₃ : ℂ} (hH₁ : InH τ₁) (hH₂ : InH τ₂)
    (h12 : IsIsogenous τ₁ τ₂) (h23 : IsIsogenous τ₂ τ₃) : IsIsogenous τ₁ τ₃ := by
  rcases h12 with ⟨M₁, hdet₁, rfl⟩
  rcases h23 with ⟨M₂, hdet₂, rfl⟩
  refine ⟨M₂ * M₁, by rw [Matrix.det_mul]; exact mul_pos hdet₂ hdet₁, ?_⟩
  unfold mobiusAct
  have hden₁ := mobius_denom_ne_zero hdet₁ hH₁
  have hden₂ := mobius_denom_ne_zero hdet₂ hH₂
  have hden12 := mobius_denom_ne_zero (show 0 < (M₂ * M₁).det by
    rw [Matrix.det_mul]; exact mul_pos hdet₂ hdet₁) hH₁
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Rat.cast_add, Rat.cast_mul] at hden12 ⊢
  set a1 : ℂ := (M₁ 0 0 : ℂ); set b1 : ℂ := (M₁ 0 1 : ℂ)
  set c1 : ℂ := (M₁ 1 0 : ℂ); set d1 : ℂ := (M₁ 1 1 : ℂ)
  set a2 : ℂ := (M₂ 0 0 : ℂ); set b2 : ℂ := (M₂ 0 1 : ℂ)
  set c2 : ℂ := (M₂ 1 0 : ℂ); set d2 : ℂ := (M₂ 1 1 : ℂ)
  have hden₂' : c2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + d2 ≠ 0 := hden₂
  rw [div_eq_div_iff hden₂' hden12]
  apply mul_right_cancel₀ hden₁
  have hL : (a2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + b2) * (c1 * τ₁ + d1) =
      (a2 * a1 + b2 * c1) * τ₁ + (a2 * b1 + b2 * d1) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]; ring
  have hR : (c2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + d2) * (c1 * τ₁ + d1) =
      (c2 * a1 + d2 * c1) * τ₁ + (c2 * b1 + d2 * d1) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]; ring
  calc (a2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + b2) *
        ((c2 * a1 + d2 * c1) * τ₁ + (c2 * b1 + d2 * d1)) * (c1 * τ₁ + d1)
      = ((a2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + b2) * (c1 * τ₁ + d1)) *
        ((c2 * a1 + d2 * c1) * τ₁ + (c2 * b1 + d2 * d1)) := by ring
    _ = ((a2 * a1 + b2 * c1) * τ₁ + (a2 * b1 + b2 * d1)) *
        ((c2 * a1 + d2 * c1) * τ₁ + (c2 * b1 + d2 * d1)) := by rw [hL]
    _ = ((a2 * a1 + b2 * c1) * τ₁ + (a2 * b1 + b2 * d1)) *
        ((c2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + d2) * (c1 * τ₁ + d1)) := by rw [hR]
    _ = ((a2 * a1 + b2 * c1) * τ₁ + (a2 * b1 + b2 * d1)) *
        (c2 * ((a1 * τ₁ + b1) / (c1 * τ₁ + d1)) + d2) * (c1 * τ₁ + d1) := by ring

end ModularSchanuel.TrdegLib
