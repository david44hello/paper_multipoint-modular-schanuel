/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ModularSchanuel.Defs.Core
public import ModularSchanuel.Defs.Inputs
public import ModularSchanuel.Proofs.TrdegLib
public import ModularSchanuel.Proofs.RamanujanFM
public import ModularSchanuel.Proofs.BertrandAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 6: Headline Theorems 1.2, 1.3(a)(b)(c), 1.3(c)_rat, and Corollary 1.4

Genuine Lean derivations over `ℂ` and `Qbar` from `ClassicalModularTheory`,
`OpenAISchanuelInput`, `OpenPaperLemma62`, and `Main1PaperEngine`:
- `thm_1_2_main2_MSCD_proof`: Full multi-point MSCD (both `(j, j', j'')` and `(J, DJ, D²J)`).
- `thm_1_2_main2_MSC_proof`: Full multi-point MSC (`trdeg ≥ m`).
- `thm_1_3_main3_a_proof`: Multi-point Modular Lindemann--Weierstrass (`3m + c + 1 + r` & `3m`).
- `thm_1_3_main3_b_proof`: Bertrand's Conjecture 3.24 (`3m + 1 + r`, both `E_k` and `J, DJ, D²J`).
- `thm_1_3_main3_c_proof` & `thm_1_3_main3_c_rat_proof`: Bertrand's Conjecture 3.25 (`P = κ Φ_{e²ab}`
  over `Qbar` and over `ℚ` assuming only `ℚ`-irreducibility).
- `cor_1_4_five_constants_proof`: Five classical constants `π, e^π, e^{π√3}, Γ(1/4), Γ(1/3)`.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel.Proofs

open ModularSchanuel ModularSchanuel.TrdegLib Set

/-! ## Shared helper lemmas for Section 6 -/

lemma cardinal_le_of_add_le_add_nat {a b : Cardinal} {k : ℕ}
    (h : a + (k : Cardinal) ≤ b + (k : Cardinal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge b Cardinal.aleph0 with hb | hb
  · have hlt' : b + (k : Cardinal) < a + (k : Cardinal) := by
      have hk : (k : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
      rcases lt_or_ge a Cardinal.aleph0 with ha | ha
      · rcases Cardinal.lt_aleph0.mp ha with ⟨na, rfl⟩
        rcases Cardinal.lt_aleph0.mp hb with ⟨nb, rfl⟩
        rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt]
        rw [Nat.cast_lt] at hlt
        omega
      · have hbk : b + (k : Cardinal) < Cardinal.aleph0 := Cardinal.add_lt_aleph0 hb hk
        exact hbk.trans_le (ha.trans le_self_add)
    exact not_lt_of_ge h hlt'
  · have hbk : b + (k : Cardinal) = b :=
      Cardinal.add_eq_left hb ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans hb)
    have hak : a + (k : Cardinal) = a :=
      Cardinal.add_eq_left (hb.trans hlt.le) ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans (hb.trans hlt.le))
    rw [hbk, hak] at h
    exact not_lt_of_ge h hlt

lemma theta_mem_adjoin_pi {S : Set ℂ} (hπ : (Real.pi : ℂ) ∈ S) :
    theta ∈ IntermediateField.adjoin Qbar S := by
  set K := IntermediateField.adjoin Qbar S
  have h1 : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin Qbar S hπ
  have hI : Complex.I ∈ K := IntermediateField.algebraMap_mem K ⟨Complex.I, I_mem_Qbar⟩
  exact K.mul_mem (K.mul_mem (K.natCast_mem 2) h1) hI

lemma mem_adjoin_Qbar_of_mem_adjoin_rat {S T : Set ℂ}
    (hST : ∀ x ∈ S, x ∈ IntermediateField.adjoin Qbar T)
    {z : ℂ} (hz : z ∈ IntermediateField.adjoin ℚ S) :
    z ∈ IntermediateField.adjoin Qbar T := by
  have hle : IntermediateField.adjoin ℚ S ≤ (IntermediateField.adjoin Qbar T).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr hST
  exact hle hz

lemma linearIndependent_cons_elim0 :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν : Fin 0 => (Fin.elim0 ν : ℂ) / theta)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  rw [Fin.sum_univ_one] at hg
  simp only [Fin.cons_zero, Algebra.smul_def, mul_one] at hg
  exact Rat.cast_eq_zero.mp hg

lemma countNonCMOrbits_of_distinct {m : ℕ} (τ : Fin m → ℂ)
    (hH : ∀ a, InH (τ a)) (hNonCM : ∀ a, ¬ IsCM (τ a))
    (hNonIso : ∀ a b, a ≠ b → ¬ IsIsogenous (τ a) (τ b)) :
    countNonCMOrbits τ = m := by
  unfold countNonCMOrbits nonCMOrbits
  have heq : {O : Set ℂ | ∃ i : Fin m, ¬ IsCM (τ i) ∧ O = {w : ℂ | IsIsogenous (τ i) w}} =
      Set.range (fun i : Fin m => {w : ℂ | IsIsogenous (τ i) w}) := by
    ext O
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hNonCM i, rfl⟩
  rw [heq]
  have hinj : Function.Injective (fun i : Fin m => {w : ℂ | IsIsogenous (τ i) w}) := by
    intro a b hab
    by_contra hne
    dsimp only at hab
    have hmem : τ b ∈ {w : ℂ | IsIsogenous (τ a) w} := by
      rw [hab]; exact isIsogenous_refl (τ b)
    exact hNonIso a b hne hmem
  rw [Set.ncard_range_of_injective hinj]
  simp

lemma countCMFields_of_distinct {c : ℕ} (τ' : Fin c → ℂ)
    (hCM : ∀ b, IsCM (τ' b))
    (hDist : ∀ b₁ b₂, b₁ ≠ b₂ →
      IntermediateField.adjoin ℚ {τ' b₁} ≠ IntermediateField.adjoin ℚ {τ' b₂}) :
    countCMFields τ' = c := by
  unfold countCMFields cmFields
  have heq : {K : IntermediateField ℚ ℂ | ∃ i : Fin c, IsCM (τ' i) ∧ K = IntermediateField.adjoin ℚ {τ' i}} =
      Set.range (fun i : Fin c => IntermediateField.adjoin ℚ {τ' i}) := by
    ext K
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hCM i, rfl⟩
  rw [heq]
  have hinj : Function.Injective (fun i : Fin c => IntermediateField.adjoin ℚ {τ' i}) := by
    intro a b hab
    by_contra hne
    exact hDist a b hne hab
  rw [Set.ncard_range_of_injective hinj]
  simp

lemma countCMFields_eq_zero_of_nonCM {m : ℕ} (τ : Fin m → ℂ)
    (hNonCM : ∀ a, ¬ IsCM (τ a)) : countCMFields τ = 0 := by
  unfold countCMFields cmFields
  have hempty : {K : IntermediateField ℚ ℂ | ∃ i : Fin m, IsCM (τ i) ∧ K = IntermediateField.adjoin ℚ {τ i}} = ∅ := by
    ext K
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i hi
    exact absurd hi (hNonCM i)
  rw [hempty, Set.ncard_empty]

lemma countNonCMOrbits_append {m c : ℕ} (τ : Fin m → ℂ) (τ' : Fin c → ℂ)
    (hτ'CM : ∀ b, IsCM (τ' b)) :
    countNonCMOrbits (Fin.append τ τ') = countNonCMOrbits τ := by
  unfold countNonCMOrbits nonCMOrbits
  congr 1
  ext O
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine Fin.addCases (motive := fun i => ¬ IsCM (Fin.append τ τ' i) →
        ∃ a : Fin m, ¬ IsCM (τ a) ∧ {w : ℂ | IsIsogenous (Fin.append τ τ' i) w} = {w : ℂ | IsIsogenous (τ a) w})
      (fun a ha => ?_) (fun b hb => ?_) i hi
    · simp only [Fin.append_left] at ha ⊢
      exact ⟨a, ha, rfl⟩
    · simp only [Fin.append_right] at hb
      exact absurd (hτ'CM b) hb
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Fin.castAdd c a, by simpa [Fin.append_left] using ha, by simp [Fin.append_left]⟩

lemma countCMFields_append {m c : ℕ} (τ : Fin m → ℂ) (τ' : Fin c → ℂ)
    (hτNonCM : ∀ a, ¬ IsCM (τ a)) :
    countCMFields (Fin.append τ τ') = countCMFields τ' := by
  unfold countCMFields cmFields
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine Fin.addCases (motive := fun i => IsCM (Fin.append τ τ' i) →
        ∃ b : Fin c, IsCM (τ' b) ∧ IntermediateField.adjoin ℚ {Fin.append τ τ' i} = IntermediateField.adjoin ℚ {τ' b})
      (fun a ha => ?_) (fun b hb => ?_) i hi
    · simp only [Fin.append_left] at ha
      exact absurd ha (hτNonCM a)
    · simp only [Fin.append_right] at hb ⊢
      exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Fin.natAdd m b, by simpa [Fin.append_right] using hb, by simp [Fin.append_right]⟩

/-! ## Theorem 1.2(a) & 1.2(b): Full multi-point MSCD and MSC -/

lemma thm_1_2_main2_MSCD_proof (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) :
    ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n, {τ i, M.j (τ i), M.j' (τ i), M.j'' (τ i)}) ∧
    ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n,
        {τ i, M.J (qNome (τ i)), M.DJ (qNome (τ i)), M.D2J (qNome (τ i))}) := by
  classical
  -- Restrict to indices i with j(τ i) ∉ {0, 1728} (which includes all non-CM points!)
  let P : Fin n → Prop := fun i => M.j (τ i) ≠ 0 ∧ M.j (τ i) ≠ 1728
  let S := {i : Fin n // P i}
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let σ : Fin k → ℂ := fun a => τ (e a).1
  have hσH : ∀ a, InH (σ a) := fun a => hτ (e a).1
  have hσj : ∀ a, M.j (σ a) ≠ 0 ∧ M.j (σ a) ≠ 1728 := fun a => (e a).2
  have hnonCM_eq : countNonCMOrbits σ = countNonCMOrbits τ := by
    unfold countNonCMOrbits nonCMOrbits
    congr 1
    ext O
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨(e a).1, ha, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hPi : P i := M.nonCM_j_ne (τ i) (hτ i) hi
      exact ⟨e.symm ⟨i, hPi⟩, by simpa [σ] using hi, by simp [σ]⟩
  have hcmStar_eq : countCMFields σ = countCMFieldsStar M.j τ := by
    unfold countCMFields cmFields countCMFieldsStar cmFieldsStar
    congr 1
    ext K
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(e a).1, ha, (e a).2.1, (e a).2.2, rfl⟩
    · rintro ⟨i, hiCM, hj0, hj1728, rfl⟩
      exact ⟨e.symm ⟨i, ⟨hj0, hj1728⟩⟩, by simpa [σ] using hiCM, by simp [σ]⟩
  have hfull := E.full_rank_trdeg σ Fin.elim0 hσH linearIndependent_cons_elim0
  rw [hnonCM_eq, hcmStar_eq, add_zero] at hfull
  -- Part 1: (j, j', j'') convention
  have hPart1 : ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n, {τ i, M.j (τ i), M.j' (τ i), M.j'' (τ i)}) := by
    let Lset : Set ℂ := ⋃ i : Fin n, {τ i, M.j (τ i), M.j' (τ i), M.j'' (τ i)}
    have hAlg : ∀ x ∈ fullRankGenSet M.E2 M.E4 M.E6 σ Fin.elim0,
        IsAlgOverQbar (insert (Real.pi : ℂ) Lset) x := by
      intro x hx
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set (Set.mem_insert _ _)
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
          have hπ_mem : (Real.pi : ℂ) ∈ insert (Real.pi : ℂ) Lset := Set.mem_insert _ _
          have hθ_mem := theta_mem_adjoin_pi hπ_mem
          have hram := lem_6_1_ramanujan_proof M (σ a) (hσH a) (hσj a).1 (hσj a).2
          have hj_field := hram.2.2.2.2.2.2.2.2.2.2.1
          set K := IntermediateField.adjoin Qbar (insert (Real.pi : ℂ) Lset)
          have h_in_K : ∀ y ∈ ({M.j (σ a), M.j' (σ a), M.j'' (σ a)} : Set ℂ), y ∈ K := by
            intro y hy
            apply IntermediateField.subset_adjoin Qbar _
            apply Set.mem_insert_of_mem
            refine Set.mem_iUnion.mpr ⟨(e a).1, ?_⟩
            rcases hy with rfl | rfl | rfl <;> simp [σ]
          have hθE2 : theta * M.E2 (σ a) ∈ K :=
            mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hj_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp))
          have hθE4 : theta ^ 2 * M.E4 (σ a) ∈ K :=
            mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hj_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp))
          have hθE6 : theta ^ 3 * M.E6 (σ a) ∈ K :=
            mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hj_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp))
          rcases ha with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_set
              (Set.mem_insert_of_mem (Real.pi : ℂ) (Set.mem_iUnion.mpr ⟨(e a).1, by simp [σ]⟩))
          · apply isAlgOverQbar_of_mem
            have : M.E2 (σ a) = (theta * M.E2 (σ a)) / theta := by field_simp [theta_ne_zero]
            rw [this]; exact K.div_mem hθE2 hθ_mem
          · apply isAlgOverQbar_of_mem
            have : M.E4 (σ a) = (theta ^ 2 * M.E4 (σ a)) / theta ^ 2 := by field_simp [theta_ne_zero]
            rw [this]; exact K.div_mem hθE4 (K.pow_mem hθ_mem 2)
          · apply isAlgOverQbar_of_mem
            have : M.E6 (σ a) = (theta ^ 3 * M.E6 (σ a)) / theta ^ 3 := by field_simp [theta_ne_zero]
            rw [this]; exact K.div_mem hθE6 (K.pow_mem hθ_mem 3)
        · rcases Set.mem_iUnion.mp hx_tor with ⟨ν, _⟩
          exact Fin.elim0 ν
    have hle1 : trdegQbar (fullRankGenSet M.E2 M.E4 M.E6 σ Fin.elim0) ≤
        trdegQbar (insert (Real.pi : ℂ) Lset) := trdegQbar_le_of_isAlg hAlg
    have hle2 : trdegQbar (insert (Real.pi : ℂ) Lset) ≤ trdegQbar Lset + 1 :=
      trdegQbar_insert_le Lset (Real.pi : ℂ)
    have hcomb : ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) + (1 : ℕ) ≤
        trdegQbar Lset + (1 : ℕ) := by
      simpa [Nat.cast_add] using hfull.trans (hle1.trans hle2)
    exact cardinal_le_of_add_le_add_nat hcomb
  -- Part 2: (J, DJ, D²J) convention
  have hPart2 : ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n,
        {τ i, M.J (qNome (τ i)), M.DJ (qNome (τ i)), M.D2J (qNome (τ i))}) := by
    let Lset : Set ℂ := ⋃ i : Fin n,
      {τ i, M.J (qNome (τ i)), M.DJ (qNome (τ i)), M.D2J (qNome (τ i))}
    have hAlg : ∀ x ∈ fullRankGenSet M.E2 M.E4 M.E6 σ Fin.elim0,
        IsAlgOverQbar (insert (Real.pi : ℂ) Lset) x := by
      intro x hx
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set (Set.mem_insert _ _)
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨a, ha⟩
          have hram := lem_6_1_ramanujan_proof M (σ a) (hσH a) (hσj a).1 (hσj a).2
          have hJ_field := hram.2.2.2.2.2.2.2.2.2.2.2
          set K := IntermediateField.adjoin Qbar (insert (Real.pi : ℂ) Lset)
          have h_in_K : ∀ y ∈ ({M.J (qNome (σ a)), M.DJ (qNome (σ a)), M.D2J (qNome (σ a))} : Set ℂ), y ∈ K := by
            intro y hy
            apply IntermediateField.subset_adjoin Qbar _
            apply Set.mem_insert_of_mem
            refine Set.mem_iUnion.mpr ⟨(e a).1, ?_⟩
            rcases hy with rfl | rfl | rfl <;> simp [σ]
          rcases ha with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem_set
              (Set.mem_insert_of_mem (Real.pi : ℂ) (Set.mem_iUnion.mpr ⟨(e a).1, by simp [σ]⟩))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
        · rcases Set.mem_iUnion.mp hx_tor with ⟨ν, _⟩
          exact Fin.elim0 ν
    have hle1 : trdegQbar (fullRankGenSet M.E2 M.E4 M.E6 σ Fin.elim0) ≤
        trdegQbar (insert (Real.pi : ℂ) Lset) := trdegQbar_le_of_isAlg hAlg
    have hle2 : trdegQbar (insert (Real.pi : ℂ) Lset) ≤ trdegQbar Lset + 1 :=
      trdegQbar_insert_le Lset (Real.pi : ℂ)
    have hcomb : ((3 * countNonCMOrbits τ + countCMFieldsStar M.j τ : ℕ) : Cardinal) + (1 : ℕ) ≤
        trdegQbar Lset + (1 : ℕ) := by
      simpa [Nat.cast_add] using hfull.trans (hle1.trans hle2)
    exact cardinal_le_of_add_le_add_nat hcomb
  exact ⟨hPart1, hPart2⟩

lemma thm_1_2_main2_MSC_proof (M : ClassicalModularTheory) (E : Main1PaperEngine M)
    {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ i, InH (τ i)) :
    ((countNonCMOrbits τ : ℕ) : Cardinal) ≤
      trdegQbar (⋃ i : Fin n, {τ i, M.j (τ i)}) := by
  classical
  -- Choose one index in Fin n for each distinct non-CM orbit
  let Oset := nonCMOrbits τ
  have hOfin : Oset.Finite := by
    have hsub : Oset ⊆ Set.range (fun i : Fin n => {w : ℂ | IsIsogenous (τ i) w}) := by
      rintro O ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    exact (Set.finite_range _).subset hsub
  let m := countNonCMOrbits τ
  have hm_card : hOfin.toFinset.card = m :=
    (Set.ncard_eq_toFinset_card Oset hOfin).symm
  let eO : Fin m ≃ hOfin.toFinset := (Finset.equivFinOfCardEq hm_card).symm
  have hrep_ex : ∀ a : Fin m, ∃ i : Fin n, ¬ IsCM (τ i) ∧ (eO a).1 = {w : ℂ | IsIsogenous (τ i) w} := by
    intro a
    exact (Set.Finite.mem_toFinset hOfin).mp (eO a).2
  choose rep hrep_nonCM hrep_eq using hrep_ex
  let τrep : Fin m → ℂ := fun a => τ (rep a)
  have hτrepH : ∀ a, InH (τrep a) := fun a => hτ (rep a)
  have hτrep_nonIso : ∀ a b : Fin m, a ≠ b → ¬ IsIsogenous (τrep a) (τrep b) := by
    intro a b hab hiso
    apply hab
    apply eO.injective
    apply Subtype.ext
    rw [hrep_eq a, hrep_eq b]
    ext w
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h1; exact isIsogenous_trans (hτrepH b) (hτrepH a) (isIsogenous_symm (hτrepH a) hiso) h1
    · intro h2; exact isIsogenous_trans (hτrepH a) (hτrepH b) hiso h2
  have hm_rep : countNonCMOrbits τrep = m :=
    countNonCMOrbits_of_distinct τrep hτrepH hrep_nonCM hτrep_nonIso
  have hmscd := (thm_1_2_main2_MSCD_proof M E τrep hτrepH).1
  rw [hm_rep] at hmscd
  have h3m : ((3 * m : ℕ) : Cardinal) ≤
      trdegQbar (⋃ a : Fin m, {τrep a, M.j (τrep a), M.j' (τrep a), M.j'' (τrep a)}) :=
    le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) hmscd
  let Sbase : Set ℂ := ⋃ a : Fin m, {τrep a, M.j (τrep a)}
  let Sderiv : Set ℂ := Set.range (fun p : Fin m × Fin 2 =>
    match p.2 with
    | ⟨0, _⟩ => M.j' (τrep p.1)
    | ⟨1, _⟩ => M.j'' (τrep p.1))
  have hsub : (⋃ a : Fin m, {τrep a, M.j (τrep a), M.j' (τrep a), M.j'' (τrep a)}) ⊆ Sbase ∪ Sderiv := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, by simp⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, by simp⟩)
    · exact Or.inr ⟨(a, ⟨0, by omega⟩), rfl⟩
    · exact Or.inr ⟨(a, ⟨1, by omega⟩), rfl⟩
  have hderiv_card : Cardinal.mk Sderiv ≤ ((2 * m : ℕ) : Cardinal) := by
    have h1 : Cardinal.mk Sderiv ≤ Cardinal.mk (Fin m × Fin 2) := Cardinal.mk_range_le
    simpa [Cardinal.mk_prod, Cardinal.mk_fintype, mul_comm] using h1
  have hle : ((3 * m : ℕ) : Cardinal) ≤ trdegQbar Sbase + ((2 * m : ℕ) : Cardinal) :=
    h3m.trans ((trdegQbar_mono hsub).trans ((trdegQbar_union_le Sbase Sderiv).trans
      (add_le_add le_rfl hderiv_card)))
  have hm_le_base : ((m : ℕ) : Cardinal) ≤ trdegQbar Sbase := by
    apply cardinal_le_of_add_le_add_nat (k := 2 * m)
    have : ((m : ℕ) : Cardinal) + ((2 * m : ℕ) : Cardinal) = ((3 * m : ℕ) : Cardinal) := by
      rw [← Nat.cast_add]; congr 1; omega
    rwa [this]
  have hSbase_sub : Sbase ⊆ ⋃ i : Fin n, {τ i, M.j (τ i)} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨rep a, ha⟩
  exact hm_le_base.trans (trdegQbar_mono hSbase_sub)

/-! ## Theorem 1.3(a): Mixed non-CM and CM algebraic arguments -/

lemma qNome_isAlgOverQbar_of_span {r : ℕ} (τTilde : Fin r → ℂ) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ (insert (1 : ℂ) (Set.range τTilde))) :
    IsAlgOverQbar (Set.range (fun ν : Fin r => qNome (τTilde ν))) (qNome x) := by
  classical
  -- Express x as c₀ * 1 + ∑ ν, c ν * τTilde ν
  have hspan' : x ∈ Submodule.span ℚ (Set.range (Fin.cons (1 : ℂ) τTilde)) := by
    have hrange : Set.range (Fin.cons (1 : ℂ) τTilde) = insert (1 : ℂ) (Set.range τTilde) := by
      ext y
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun ν => Or.inr ⟨ν, rfl⟩) i
      · rintro (rfl | ⟨ν, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨ν.succ, rfl⟩
    rwa [hrange]
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan'
  rcases hspan' with ⟨c, hc⟩
  -- Clear denominators of c : Fin (r + 1) → ℚ
  let D : ℕ := ∏ i : Fin (r + 1), (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
  have hD_ne : D ≠ 0 := Nat.ne_of_gt hD_pos
  have hmul_int : ∀ i : Fin (r + 1), ∃ n : ℤ, (D : ℚ) * c i = (n : ℚ) := by
    intro i
    have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(c i).num * (q : ℤ), ?_⟩
    calc (D : ℚ) * c i = (q : ℚ) * (c i * ((c i).den : ℚ)) := by rw [hq]; push_cast; ring
      _ = (q : ℚ) * ((c i).num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((c i).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose a ha using hmul_int
  have hDx : (D : ℂ) * x = (a 0 : ℂ) + ∑ ν : Fin r, (a ν.succ : ℂ) * τTilde ν := by
    have hc' : x = (c 0 : ℂ) + ∑ ν : Fin r, (c ν.succ : ℂ) * τTilde ν := by
      rw [← hc, Fin.sum_univ_succ]
      simp [Algebra.smul_def]
    rw [hc', mul_add, Finset.mul_sum]
    have h0 : (D : ℂ) * (c 0 : ℂ) = (a 0 : ℂ) := by
      exact_mod_cast ha 0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hν : (D : ℂ) * (c ν.succ : ℂ) = (a ν.succ : ℂ) := by
      exact_mod_cast ha ν.succ
    rw [← mul_assoc, hν]
  have hpow : qNome x ^ D = ∏ ν : Fin r, (qNome (τTilde ν)) ^ (a ν.succ) := by
    unfold qNome
    rw [← Complex.exp_nat_mul]
    have harg : (D : ℂ) * (theta * x) =
        (a 0 : ℂ) * (2 * Real.pi * Complex.I) + ∑ ν : Fin r, (a ν.succ : ℂ) * (theta * τTilde ν) := by
      have h1 : (D : ℂ) * (theta * x) = theta * ((D : ℂ) * x) := by ring
      rw [h1, hDx, mul_add, Finset.mul_sum]
      unfold theta
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun ν _ => ?_; ring
    rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨a 0, rfl⟩, one_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun ν _ => ?_
    rw [Complex.exp_int_mul]
  refine isAlgOverQbar_of_pow_eq hD_ne hpow ?_
  apply isAlgOverQbar_of_mem
  set K := IntermediateField.adjoin Qbar (Set.range (fun ν : Fin r => qNome (τTilde ν)))
  exact K.prod_mem fun ν _ =>
    K.toSubfield.zpow_mem (IntermediateField.subset_adjoin Qbar _ ⟨ν, rfl⟩) (a ν.succ)

lemma thm_1_3_main3_a_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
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
      | ⟨2, _⟩ => M.j'' (τ p.1)) := by
  dsimp only
  let Ecm : Fin c → ℂ := fun b => if M.j (τ' b) ≠ 0 then M.E4 (τ' b) else M.E6 (τ' b)
  let τAll : Fin (m + c) → ℂ := Fin.append τ τ'
  have hτAllH : ∀ i, InH (τAll i) :=
    Fin.addCases (motive := fun i => InH (τAll i))
      (fun a => by simpa [τAll, Fin.append_left] using hτH a)
      (fun b => by simpa [τAll, Fin.append_right] using (hτ'CM b).1)
  have hm_eq : countNonCMOrbits τAll = m := by
    rw [countNonCMOrbits_append τ τ' hτ'CM]
    exact countNonCMOrbits_of_distinct τ hτH hτNonCM hτNonIso
  have hc_eq : countCMFields τAll = c := by
    rw [countCMFields_append τ τ' hτNonCM]
    exact countCMFields_of_distinct τ' hτ'CM hτ'Dist
  let ζ : Fin r → ℂ := fun ν => theta * τTilde ν
  have hζIndep : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun ν => ζ ν / theta)) := by
    have hfun : (fun ν => ζ ν / theta) = τTilde := by
      ext ν; simp [ζ, mul_div_cancel_left₀ _ theta_ne_zero]
    rwa [hfun]
  have hfull := E.full_rank_trdeg τAll ζ hτAllH hζIndep
  rw [hm_eq, hc_eq] at hfull
  let f := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (Sum.elim (fun ν : Fin r => qNome (τTilde ν))
      (Sum.elim (fun p : Fin m × Fin 3 =>
          match p.2 with
          | ⟨0, _⟩ => M.E2 (τ p.1)
          | ⟨1, _⟩ => M.E4 (τ p.1)
          | ⟨2, _⟩ => M.E6 (τ p.1))
        Ecm))
  have hPart1 : AlgIndepQbar f := by
    apply algIndepQbar_of_isAlg_le_trdeg f (S := fullRankGenSet M.E2 M.E4 M.E6 τAll ζ)
    · intro x hx
      have hπ_in : (Real.pi : ℂ) ∈ Set.range f := ⟨Sum.inl (), rfl⟩
      have hθ_alg : IsAlgOverQbar (Set.range f) theta :=
        isAlgOverQbar_of_mem (theta_mem_adjoin_pi hπ_in)
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set hπ_in
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨i, hi⟩
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i hi
          · intro ha
            simp only [τAll, Fin.append_left] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact isAlgOverQbar_of_mem_Qbar (hτAlg a)
            · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (Sum.inl (a, ⟨0, by omega⟩))), rfl⟩
            · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (Sum.inl (a, ⟨1, by omega⟩))), rfl⟩
            · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (Sum.inl (a, ⟨2, by omega⟩))), rfl⟩
          · intro hb
            simp only [τAll, Fin.append_right] at hb
            have hEcm_in : Ecm b ∈ Set.range f := ⟨Sum.inr (Sum.inr (Sum.inr b)), rfl⟩
            have hE4_alg : IsAlgOverQbar (Set.range f) (M.E4 (τ' b)) := by
              by_cases hj0 : M.j (τ' b) ≠ 0
              · have : Ecm b = M.E4 (τ' b) := by simp [Ecm, hj0]
                rw [← this]; exact isAlgOverQbar_of_mem_set hEcm_in
              · push Not at hj0
                have hE4_0 : M.E4 (τ' b) = 0 := by
                  have hjdef := M.j_def (τ' b) (hτ'CM b).1
                  rw [hj0] at hjdef
                  have hnum : 1728 * M.E4 (τ' b) ^ 3 = 0 :=
                    (div_eq_zero_iff.mp hjdef.symm).resolve_right (M.delta_ne_zero (τ' b) (hτ'CM b).1)
                  have hpow3 : M.E4 (τ' b) ^ 3 = 0 := (mul_eq_zero.mp hnum).resolve_left (by norm_num)
                  by_contra hne
                  exact pow_ne_zero 3 hne hpow3
                rw [hE4_0]; exact isAlgOverQbar_of_mem_Qbar Qbar.zero_mem
            have hE6_alg : IsAlgOverQbar (Set.range f) (M.E6 (τ' b)) := by
              by_cases hj0 : M.j (τ' b) ≠ 0
              · have hEcm_eq : Ecm b = M.E4 (τ' b) := by simp [Ecm, hj0]
                have hE4_ne : M.E4 (τ' b) ≠ 0 := E4_ne_zero_of_j_ne_zero M (hτ'CM b).1 hj0
                have hpow : M.E6 (τ' b) ^ 2 = ((M.j (τ' b) - 1728) / M.j (τ' b)) * M.E4 (τ' b) ^ 3 := by
                  have hΔ := M.delta_ne_zero (τ' b) (hτ'CM b).1
                  have hjdef := M.j_def (τ' b) (hτ'CM b).1
                  rw [hjdef] at hj0 ⊢
                  field_simp [hΔ, hj0, hE4_ne]
                  ring
                refine isAlgOverQbar_of_pow_eq (n := 2) (by norm_num) hpow ?_
                have hjQ := M.cm_j_mem_Qbar (τ' b) (hτ'CM b)
                apply isAlgOverQbar_of_mem
                set K := IntermediateField.adjoin Qbar (Set.range f)
                have hjK : M.j (τ' b) ∈ K := IntermediateField.algebraMap_mem K ⟨M.j (τ' b), hjQ⟩
                have hE4K : M.E4 (τ' b) ∈ K := by
                  rw [← hEcm_eq]; exact IntermediateField.subset_adjoin Qbar _ hEcm_in
                exact K.mul_mem (K.div_mem (K.sub_mem hjK (K.natCast_mem 1728)) hjK) (K.pow_mem hE4K 3)
              · have : Ecm b = M.E6 (τ' b) := by simp [Ecm, hj0]
                rw [← this]; exact isAlgOverQbar_of_mem_set hEcm_in
            rcases hb with rfl | rfl | rfl | rfl
            · exact isAlgOverQbar_of_mem_Qbar (hτ'Alg b)
            · have hE2_cm := (lem_6_2_FM_CM_proof M L62 (τ' b) (hτ'CM b)).2
              refine isAlgOverQbar_trans (fun y hy => ?_) hE2_cm
              rcases hy with rfl | rfl | rfl
              · exact isAlgOverQbar_of_mem_set hπ_in
              · exact hE4_alg
              · exact hE6_alg
            · exact hE4_alg
            · exact hE6_alg
        · rcases Set.mem_iUnion.mp hx_tor with ⟨ν, hν⟩
          rcases hν with rfl | rfl
          · have hτT_Qbar : τTilde ν ∈ Qbar := by
              have hmem := hBasisSub ⟨ν, rfl⟩
              rcases hmem with ⟨a, ha⟩ | ⟨b, hb⟩
              · rw [← ha]; exact hτAlg a
              · rw [← hb]; exact hτ'Alg b
            exact hθ_alg.mul (isAlgOverQbar_of_mem_Qbar hτT_Qbar)
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inl ν), rfl⟩
    · have hcard : Cardinal.mk (Unit ⊕ Fin r ⊕ (Fin m × Fin 3) ⊕ Fin c) =
          ((3 * m + c + 1 + r : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
        congr 1; omega
      rw [hcard]
      exact hfull
  -- Part 2: {j(τ_a), j'(τ_a), j''(τ_a)} (3m numbers)
  let g : Fin m × Fin 3 → ℂ := fun p =>
    match p.2 with
    | ⟨0, _⟩ => M.j (τ p.1)
    | ⟨1, _⟩ => M.j' (τ p.1)
    | ⟨2, _⟩ => M.j'' (τ p.1)
  have hPart2 : AlgIndepQbar g := by
    have hmscd := (thm_1_2_main2_MSCD_proof M E τ hτH).1
    rw [countNonCMOrbits_of_distinct τ hτH hτNonCM hτNonIso] at hmscd
    have h3m : ((3 * m : ℕ) : Cardinal) ≤
        trdegQbar (⋃ a : Fin m, {τ a, M.j (τ a), M.j' (τ a), M.j'' (τ a)}) :=
      le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) hmscd
    apply algIndepQbar_of_isAlg_le_trdeg g
      (S := ⋃ a : Fin m, {τ a, M.j (τ a), M.j' (τ a), M.j'' (τ a)})
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
      rcases ha with rfl | rfl | rfl | rfl
      · exact isAlgOverQbar_of_mem_Qbar (hτAlg a)
      · exact isAlgOverQbar_of_mem_set ⟨(a, ⟨0, by omega⟩), rfl⟩
      · exact isAlgOverQbar_of_mem_set ⟨(a, ⟨1, by omega⟩), rfl⟩
      · exact isAlgOverQbar_of_mem_set ⟨(a, ⟨2, by omega⟩), rfl⟩
    · have hcard : Cardinal.mk (Fin m × Fin 3) = ((3 * m : ℕ) : Cardinal) := by
        simp [Cardinal.mk_prod, Cardinal.mk_fintype, mul_comm]
      rw [hcard]
      exact h3m
  exact ⟨hPart1, hPart2⟩

/-! ## Theorem 1.3(b): Bertrand's Conjecture 3.24 -/

lemma linearIndependent_log_theta_of_multIndepTuple {r : ℕ} (q logq : Fin r → ℂ)
    (hMult : MultIndepTuple q) (hLog : ∀ k, Complex.exp (logq k) = q k) :
    LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun k => logq k / theta)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Clear denominators of c : Fin (r + 1) → ℚ
  let D : ℕ := ∏ i : Fin (r + 1), (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
  have hmul_int : ∀ i : Fin (r + 1), ∃ n : ℤ, (D : ℚ) * c i = (n : ℚ) := by
    intro i
    have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨t, ht⟩
    refine ⟨(c i).num * (t : ℤ), ?_⟩
    calc (D : ℚ) * c i = (t : ℚ) * (c i * ((c i).den : ℚ)) := by rw [ht]; push_cast; ring
      _ = (t : ℚ) * ((c i).num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((c i).num * (t : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose a ha using hmul_int
  have hlin : (a 0 : ℂ) * theta + ∑ k : Fin r, (a k.succ : ℂ) * logq k = 0 := by
    have hc' : (c 0 : ℂ) + ∑ k : Fin r, (c k.succ : ℂ) * (logq k / theta) = 0 := by
      rw [Fin.sum_univ_succ] at hc
      simpa [Algebra.smul_def] using hc
    have hmul := congr_arg (fun z => (D : ℂ) * theta * z) hc'
    simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
    have h0 : (D : ℂ) * theta * (c 0 : ℂ) = (a 0 : ℂ) * theta := by
      have hq : (D : ℂ) * (c 0 : ℂ) = (a 0 : ℂ) := by exact_mod_cast ha 0
      linear_combination theta * hq
    rw [h0] at hmul
    convert hmul using 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (D : ℂ) * (c k.succ : ℂ) = (a k.succ : ℂ) := by exact_mod_cast ha k.succ
    have hdiv : theta * (logq k / theta) = logq k := mul_div_cancel₀ _ theta_ne_zero
    calc (a k.succ : ℂ) * logq k
        = ((D : ℂ) * (c k.succ : ℂ)) * (theta * (logq k / theta)) := by rw [hk, hdiv]
      _ = (D : ℂ) * theta * ((c k.succ : ℂ) * (logq k / theta)) := by ring
  have hprod : (∏ k : Fin r, (q k) ^ (a k.succ)) = 1 := by
    have h1 : ∑ k : Fin r, (a k.succ : ℂ) * logq k = (-a 0 : ℤ) * (2 * Real.pi * Complex.I) := by
      unfold theta at hlin
      push_cast
      linear_combination hlin
    have hexp := congr_arg Complex.exp h1
    rw [Complex.exp_sum, Complex.exp_eq_one_iff.mpr ⟨-a 0, rfl⟩] at hexp
    convert hexp using 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Complex.exp_int_mul, hLog k]
  have ha_succ : ∀ k : Fin r, a k.succ = 0 := hMult (fun k => a k.succ) hprod
  have ha0 : a 0 = 0 := by
    have hsum0 : ∑ k : Fin r, (a k.succ : ℂ) * logq k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [ha_succ k]; simp
    rw [hsum0, add_zero] at hlin
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right theta_ne_zero)
  intro i
  have hDi : (D : ℚ) * c i = 0 := by
    rw [ha i]
    refine Fin.cases (by simp [ha0]) (fun k => by simp [ha_succ k]) i
  exact (mul_eq_zero.mp hDi).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))

lemma thm_1_3_main3_b_proof (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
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
          | ⟨2, _⟩ => M.D2J (q p.1)))) := by
  let τ : Fin m → ℂ := fun i => logq i / theta
  have hτH : ∀ i, InH (τ i) := fun i => inH_of_exp_norm_lt_one (hqLt i) (hLog i)
  have hqN : ∀ i, qNome (τ i) = q i := fun i => by
    unfold qNome
    rw [show theta * τ i = logq i from mul_div_cancel₀ _ theta_ne_zero, hLog i]
  -- Step 1: Every τ i is transcendental (hence non-CM) via OpenAI Schanuel on ![theta, logq i]
  have hNonCM : ∀ i, ¬ IsCM (τ i) := by
    intro i hCM
    have hτQ : τ i ∈ Qbar := (cm_params_pos hCM.1 hCM.2.choose_spec.choose_spec).2.1
    have hMult1 : MultIndepTuple (![q i] : Fin 1 → ℂ) := by
      intro e he k
      fin_cases k
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at he
      have hnorm : ‖q i‖ ^ (e 0) = 1 := by rw [← norm_zpow, he, norm_one]
      have hlog := congr_arg Real.log hnorm
      rw [Real.log_zpow, Real.log_one] at hlog
      have hlt0 : Real.log ‖q i‖ < 0 := Real.log_neg (hqPos i) (hqLt i)
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right (ne_of_lt hlt0))
    let v1 : Fin 2 → ℂ := Fin.cons (1 : ℂ) (fun k : Fin 1 => (![logq i] : Fin 1 → ℂ) k / theta)
    have hLI1 : LinearIndependent ℚ v1 := linearIndependent_log_theta_of_multIndepTuple ![q i] ![logq i] hMult1
      (fun k => by fin_cases k; exact hLog i)
    have hLIw : LinearIndependent ℚ (![theta, logq i] : Fin 2 → ℂ) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ a : Fin 2, g a • v1 a = 0 := by
        have h1 : (g 0 : ℂ) * theta + (g 1 : ℂ) * logq i = 0 := by
          rw [Fin.sum_univ_two] at hg
          simpa [Algebra.smul_def] using hg
        rw [Fin.sum_univ_two]
        simp only [v1, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Algebra.smul_def, mul_one]
        have := congr_arg (· / theta) h1
        simp only [add_div, zero_div, mul_div_cancel_right₀ _ theta_ne_zero, mul_div_assoc] at this
        exact this
      exact Fintype.linearIndependent_iff.mp hLI1 g hg'
    have hSch := S.exp_schanuel ![theta, logq i] hLIw
    have hAlg : ∀ x ∈ Set.range (![theta, logq i] : Fin 2 → ℂ) ∪
        Set.range (fun k : Fin 2 => Complex.exp (![theta, logq i] k)),
        IsAlgOverQbar {theta} x := by
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · fin_cases k
        · exact isAlgOverQbar_of_mem_set rfl
        · have hlog_eq : logq i = theta * τ i := (mul_div_cancel₀ _ theta_ne_zero).symm
          have hk1 : (![theta, logq i] : Fin 2 → ℂ) ⟨1, by omega⟩ = logq i := rfl
          rw [hk1, hlog_eq]
          have h1 : IsAlgOverQbar {theta} theta := isAlgOverQbar_of_mem_set rfl
          have h2 : IsAlgOverQbar {theta} (τ i) := isAlgOverQbar_of_mem_Qbar hτQ
          exact h1.mul h2
      · fin_cases k
        · dsimp only
          have hk0 : (![theta, logq i] : Fin 2 → ℂ) ⟨0, by omega⟩ = theta := rfl
          have h1 : Complex.exp theta = 1 := Complex.exp_eq_one_iff.mpr ⟨1, by unfold theta; ring⟩
          rw [hk0, h1]; exact isAlgOverQbar_of_mem_Qbar Qbar.one_mem
        · dsimp only
          have hk1 : (![theta, logq i] : Fin 2 → ℂ) ⟨1, by omega⟩ = logq i := rfl
          rw [hk1, hLog i]; exact isAlgOverQbar_of_mem_Qbar (hqAlg i)
    have hle1 : trdegQbar ({theta} : Set ℂ) ≤ 1 := by
      simpa using trdegQbar_le_cardinalMk ({theta} : Set ℂ)
    have hle : ((2 : ℕ) : Cardinal.{0}) ≤ ((1 : ℕ) : Cardinal.{0}) := by
      simpa using hSch.trans ((trdegQbar_le_of_isAlg hAlg).trans hle1)
    have h21 : (2 : ℕ) ≤ 1 := Nat.cast_le.mp hle
    omega
  -- Step 2: Pairwise non-isogenous via OpenAI Schanuel on ![theta, logq i, logq j]
  have hNonIso : ∀ i j, i ≠ j → ¬ IsIsogenous (τ i) (τ j) := by
    intro i j hij hiso
    have hMult2 : MultIndepTuple (![q i, q j] : Fin 2 → ℂ) := by
      intro e he k
      rw [Fin.prod_univ_two] at he
      have h01 := hPairIndep i j hij (e 0) (e 1) he
      fin_cases k
      · exact h01.1
      · exact h01.2
    let v2 : Fin 3 → ℂ := Fin.cons (1 : ℂ) (fun k : Fin 2 => (![logq i, logq j] : Fin 2 → ℂ) k / theta)
    have hLI2 : LinearIndependent ℚ v2 := linearIndependent_log_theta_of_multIndepTuple ![q i, q j] ![logq i, logq j] hMult2
      (fun k => by fin_cases k; exact hLog i; exact hLog j)
    have hLIw : LinearIndependent ℚ (![theta, logq i, logq j] : Fin 3 → ℂ) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ a : Fin 3, g a • v2 a = 0 := by
        have h1 : (g 0 : ℂ) * theta + (g 1 : ℂ) * logq i + (g 2 : ℂ) * logq j = 0 := by
          rw [Fin.sum_univ_three] at hg
          simpa [Algebra.smul_def, add_assoc] using hg
        rw [Fin.sum_univ_three]
        simp only [v2, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Algebra.smul_def, mul_one]
        have := congr_arg (· / theta) h1
        simp only [add_div, zero_div, mul_div_cancel_right₀ _ theta_ne_zero, mul_div_assoc] at this
        exact this
      exact Fintype.linearIndependent_iff.mp hLI2 g hg'
    have hSch := S.exp_schanuel ![theta, logq i, logq j] hLIw
    rcases hiso with ⟨A, _, hτj_eq⟩
    have hAlg : ∀ x ∈ Set.range (![theta, logq i, logq j] : Fin 3 → ℂ) ∪
        Set.range (fun k : Fin 3 => Complex.exp (![theta, logq i, logq j] k)),
        IsAlgOverQbar {theta, logq i} x := by
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · fin_cases k
        · exact isAlgOverQbar_of_mem_set (by simp)
        · exact isAlgOverQbar_of_mem_set (by simp)
        · change IsAlgOverQbar {theta, logq i} (logq j)
          have hlogj : logq j = theta * mobiusAct A (logq i / theta) := by
            rw [← hτj_eq]; exact (mul_div_cancel₀ _ theta_ne_zero).symm
          rw [hlogj]
          apply isAlgOverQbar_of_mem
          set K := IntermediateField.adjoin Qbar ({theta, logq i} : Set ℂ)
          have hθK : theta ∈ K := IntermediateField.subset_adjoin Qbar _ (by simp)
          have hliK : logq i ∈ K := IntermediateField.subset_adjoin Qbar _ (by simp)
          have hτiK : logq i / theta ∈ K := K.div_mem hliK hθK
          unfold mobiusAct
          refine K.mul_mem hθK (K.div_mem ?_ ?_)
          · exact K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
              (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩)
          · exact K.add_mem (K.mul_mem (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩) hτiK)
              (IntermediateField.algebraMap_mem K ⟨_, rat_mem_Qbar _⟩)
      · fin_cases k
        · dsimp only
          have hk0 : (![theta, logq i, logq j] : Fin 3 → ℂ) ⟨0, by omega⟩ = theta := rfl
          rw [hk0, Complex.exp_eq_one_iff.mpr ⟨1, by unfold theta; ring⟩]
          exact isAlgOverQbar_of_mem_Qbar Qbar.one_mem
        · dsimp only
          have hk1 : (![theta, logq i, logq j] : Fin 3 → ℂ) ⟨1, by omega⟩ = logq i := rfl
          rw [hk1, hLog i]; exact isAlgOverQbar_of_mem_Qbar (hqAlg i)
        · dsimp only
          have hk2 : (![theta, logq i, logq j] : Fin 3 → ℂ) ⟨2, by omega⟩ = logq j := rfl
          rw [hk2, hLog j]; exact isAlgOverQbar_of_mem_Qbar (hqAlg j)
    have hle2 : trdegQbar ({theta, logq i} : Set ℂ) ≤ 2 := by
      refine (trdegQbar_le_cardinalMk _).trans ?_
      have hsub : ({theta, logq i} : Set ℂ) = Set.range (![theta, logq i] : Fin 2 → ℂ) := by
        ext z; simp [or_comm]
      rw [hsub]
      exact Cardinal.mk_range_le.trans (by simp)
    have hle : ((3 : ℕ) : Cardinal.{0}) ≤ ((2 : ℕ) : Cardinal.{0}) := by
      simpa using hSch.trans ((trdegQbar_le_of_isAlg hAlg).trans hle2)
    have h32 : (3 : ℕ) ≤ 2 := Nat.cast_le.mp hle
    omega
  -- Step 3: Apply Main1PaperEngine to τ and ζ = logq ∘ idx
  let ζ : Fin r → ℂ := fun k => logq (idx k)
  have hζIndep : LinearIndependent ℚ (Fin.cons (1 : ℂ) (fun k => ζ k / theta)) :=
    linearIndependent_log_theta_of_multIndepTuple (q ∘ idx) ζ hMax.2.1 (fun k => hLog (idx k))
  have hfull := E.full_rank_trdeg τ ζ hτH hζIndep
  rw [countNonCMOrbits_of_distinct τ hτH hNonCM hNonIso, countCMFields_eq_zero_of_nonCM τ hNonCM,
    add_zero] at hfull
  -- Every τ j lies in Qbar(π, logq (idx 1), ..., logq (idx r))
  have hτ_in_field : ∀ j : Fin m, τ j ∈ IntermediateField.adjoin Qbar
      (insert (Real.pi : ℂ) (Set.range ζ)) := by
    intro j
    rcases hMax.2.2 j with ⟨d, e, hd0, hpow⟩
    have hexp_eq : Complex.exp ((d : ℂ) * logq j - ∑ k : Fin r, (e k : ℂ) * ζ k) = 1 := by
      rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_sum, hLog j]
      have hprod : ∏ k : Fin r, Complex.exp ((e k : ℂ) * ζ k) =
          ∏ k : Fin r, (q (idx k)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => by rw [Complex.exp_int_mul, hLog (idx k)]
      rw [hprod, hpow, div_self (Finset.prod_ne_zero_iff.mpr fun k _ =>
        zpow_ne_zero (e k) (norm_pos_iff.mp (hqPos (idx k))))]
    rw [Complex.exp_eq_one_iff] at hexp_eq
    rcases hexp_eq with ⟨n0, hn0⟩
    have hτj_eq : τ j = ((n0 : ℂ) * theta + ∑ k : Fin r, (e k : ℂ) * ζ k) / ((d : ℂ) * theta) := by
      have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      have hlogj : (d : ℂ) * logq j = (n0 : ℂ) * theta + ∑ k : Fin r, (e k : ℂ) * ζ k := by
        unfold theta; linear_combination hn0
      change logq j / theta = _
      field_simp [theta_ne_zero, hdC]
      linear_combination hlogj
    rw [hτj_eq]
    set K := IntermediateField.adjoin Qbar (insert (Real.pi : ℂ) (Set.range ζ))
    have hθK : theta ∈ K := theta_mem_adjoin_pi (Set.mem_insert _ _)
    refine K.div_mem (K.add_mem (K.mul_mem (K.intCast_mem n0) hθK) ?_)
      (K.mul_mem (K.intCast_mem d) hθK)
    exact K.sum_mem fun k _ => K.mul_mem (K.intCast_mem (e k))
      (IntermediateField.subset_adjoin Qbar _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
  -- Part 1: (π, logq ∘ idx, E₂, E₄, E₆)
  let fE := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (Sum.elim (fun k : Fin r => logq (idx k))
      (fun p : Fin m × Fin 3 =>
        match p.2 with
        | ⟨0, _⟩ => M.E2 (τ p.1)
        | ⟨1, _⟩ => M.E4 (τ p.1)
        | ⟨2, _⟩ => M.E6 (τ p.1)))
  have hPart1 : AlgIndepQbar fE := by
    apply algIndepQbar_of_isAlg_le_trdeg fE (S := fullRankGenSet M.E2 M.E4 M.E6 τ ζ)
    · intro x hx
      have hsub_base : insert (Real.pi : ℂ) (Set.range ζ) ⊆ Set.range fE := by
        intro y hy
        rcases hy with rfl | ⟨k, rfl⟩
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr (Sum.inl k), rfl⟩
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set ⟨Sum.inl (), rfl⟩
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨i, hi⟩
          rcases hi with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem
              (IntermediateField.adjoin.mono Qbar _ _ hsub_base (hτ_in_field i))
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨0, by omega⟩)), rfl⟩
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨1, by omega⟩)), rfl⟩
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inr (i, ⟨2, by omega⟩)), rfl⟩
        · rcases Set.mem_iUnion.mp hx_tor with ⟨k, hk⟩
          rcases hk with rfl | rfl
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inl k), rfl⟩
          · rw [show Complex.exp (ζ k) = q (idx k) from hLog (idx k)]
            exact isAlgOverQbar_of_mem_Qbar (hqAlg (idx k))
    · have hcard : Cardinal.mk (Unit ⊕ Fin r ⊕ (Fin m × Fin 3)) =
          ((3 * m + 1 + r : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
        congr 1; omega
      rw [hcard]; exact hfull
  -- Part 2: (π, logq ∘ idx, J, DJ, D²J)
  let fJ := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
    (Sum.elim (fun k : Fin r => logq (idx k))
      (fun p : Fin m × Fin 3 =>
        match p.2 with
        | ⟨0, _⟩ => M.J (q p.1)
        | ⟨1, _⟩ => M.DJ (q p.1)
        | ⟨2, _⟩ => M.D2J (q p.1)))
  have hPart2 : AlgIndepQbar fJ := by
    apply algIndepQbar_of_isAlg_le_trdeg fJ (S := fullRankGenSet M.E2 M.E4 M.E6 τ ζ)
    · intro x hx
      have hsub_base : insert (Real.pi : ℂ) (Set.range ζ) ⊆ Set.range fJ := by
        intro y hy
        rcases hy with rfl | ⟨k, rfl⟩
        · exact ⟨Sum.inl (), rfl⟩
        · exact ⟨Sum.inr (Sum.inl k), rfl⟩
      unfold fullRankGenSet at hx
      rcases hx with rfl | hx_union
      · exact isAlgOverQbar_of_mem_set ⟨Sum.inl (), rfl⟩
      · rcases hx_union with hx_mod | hx_tor
        · rcases Set.mem_iUnion.mp hx_mod with ⟨i, hi⟩
          have hjne := M.nonCM_j_ne (τ i) (hτH i) (hNonCM i)
          have hJ_field := (lem_6_1_ramanujan_proof M (τ i) (hτH i) hjne.1 hjne.2).2.2.2.2.2.2.2.2.2.2.2
          have h_in_K : ∀ y ∈ ({M.J (qNome (τ i)), M.DJ (qNome (τ i)), M.D2J (qNome (τ i))} : Set ℂ),
              y ∈ IntermediateField.adjoin Qbar (Set.range fJ) := by
            intro y hy
            apply IntermediateField.subset_adjoin Qbar _
            rw [hqN i] at hy
            rcases hy with rfl | rfl | rfl
            · exact ⟨Sum.inr (Sum.inr (i, ⟨0, by omega⟩)), rfl⟩
            · exact ⟨Sum.inr (Sum.inr (i, ⟨1, by omega⟩)), rfl⟩
            · exact ⟨Sum.inr (Sum.inr (i, ⟨2, by omega⟩)), rfl⟩
          rcases hi with rfl | rfl | rfl | rfl
          · exact isAlgOverQbar_of_mem
              (IntermediateField.adjoin.mono Qbar _ _ hsub_base (hτ_in_field i))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
          · exact isAlgOverQbar_of_mem (mem_adjoin_Qbar_of_mem_adjoin_rat h_in_K
              (by rw [hJ_field]; exact IntermediateField.subset_adjoin ℚ _ (by simp)))
        · rcases Set.mem_iUnion.mp hx_tor with ⟨k, hk⟩
          rcases hk with rfl | rfl
          · exact isAlgOverQbar_of_mem_set ⟨Sum.inr (Sum.inl k), rfl⟩
          · rw [show Complex.exp (ζ k) = q (idx k) from hLog (idx k)]
            exact isAlgOverQbar_of_mem_Qbar (hqAlg (idx k))
    · have hcard : Cardinal.mk (Unit ⊕ Fin r ⊕ (Fin m × Fin 3)) =
          ((3 * m + 1 + r : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
        congr 1; omega
      rw [hcard]; exact hfull
  exact ⟨hPart1, hPart2⟩

/-! ## Theorem 1.3(c) & 1.3(c)_rat: Bertrand's Conjecture 3.25 -/

/-- `J(q₁)` is transcendental over `Qbar` for every algebraic nome `0 < ‖q₁‖ < 1`. -/
lemma J_transcendental_of_alg_nome (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
    (E : Main1PaperEngine M)
    {q₁ : ℂ} (hq₁Alg : q₁ ∈ Qbar) (hq₁Pos : 0 < ‖q₁‖) (hq₁Lt : ‖q₁‖ < 1) :
    ¬ IsAlgebraic Qbar (M.J q₁) := by
  have hq₁Ne : q₁ ≠ 0 := norm_pos_iff.mp hq₁Pos
  have hMult1 : MultIndepTuple (![q₁] : Fin 1 → ℂ) := by
    intro e he k
    fin_cases k
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at he
    have hnorm : ‖q₁‖ ^ (e 0) = 1 := by rw [← norm_zpow, he, norm_one]
    have hlog := congr_arg Real.log hnorm
    rw [Real.log_zpow, Real.log_one] at hlog
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right (ne_of_lt (Real.log_neg hq₁Pos hq₁Lt)))
  have hMax : IsMaxMultIndepSubtuple (![q₁] : Fin 1 → ℂ) id := by
    refine ⟨Function.injective_id, hMult1, fun j => ?_⟩
    fin_cases j
    exact ⟨1, fun _ => 1, one_ne_zero, by simp⟩
  have hB := (thm_1_3_main3_b_proof M S E ![q₁] ![Complex.log q₁] id
    (fun i => by fin_cases i; exact hq₁Alg)
    (fun i => by fin_cases i; exact hq₁Pos)
    (fun i => by fin_cases i; exact hq₁Lt)
    (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
    hMax
    (fun i => by fin_cases i; exact Complex.exp_log hq₁Ne)).2
  exact transcendental_of_algIndep _ hB (Sum.inr (Sum.inr (0, ⟨0, by omega⟩)))

/-- If `P ∈ Qbar[X, Y]` is nonzero and vanishes at `(J q₁, J q₂)`, then `q₁, q₂` are
multiplicatively dependent. -/
lemma not_multIndepPair_of_mvPoly_zero (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
    (E : Main1PaperEngine M)
    {q₁ q₂ : ℂ} (hq₁Alg : q₁ ∈ Qbar) (hq₂Alg : q₂ ∈ Qbar)
    (hq₁Pos : 0 < ‖q₁‖) (hq₁Lt : ‖q₁‖ < 1)
    (hq₂Pos : 0 < ‖q₂‖) (hq₂Lt : ‖q₂‖ < 1)
    {P : MvPolynomial (Fin 2) Qbar} (hPne : P ≠ 0)
    (hPzero : MvPolynomial.aeval (R := Qbar) ![M.J q₁, M.J q₂] P = 0) :
    ¬ MultIndepPair q₁ q₂ := by
  intro hPair
  have hq₁Ne : q₁ ≠ 0 := norm_pos_iff.mp hq₁Pos
  have hq₂Ne : q₂ ≠ 0 := norm_pos_iff.mp hq₂Pos
  have hMult2 : MultIndepTuple (![q₁, q₂] : Fin 2 → ℂ) := by
    intro e he k
    rw [Fin.prod_univ_two] at he
    have h01 := hPair (e 0) (e 1) he
    fin_cases k
    · exact h01.1
    · exact h01.2
  have hMax : IsMaxMultIndepSubtuple (![q₁, q₂] : Fin 2 → ℂ) id := by
    refine ⟨Function.injective_id, hMult2, fun j => ?_⟩
    fin_cases j
    · exact ⟨1, ![1, 0], one_ne_zero, by simp [Fin.prod_univ_two]⟩
    · exact ⟨1, ![0, 1], one_ne_zero, by simp [Fin.prod_univ_two]⟩
  have hPairAll : ∀ i j : Fin 2, i ≠ j → MultIndepPair (![q₁, q₂] i) (![q₁, q₂] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hPair
    · intro a b hab
      have hba := hPair b a (by rwa [mul_comm])
      exact ⟨hba.2, hba.1⟩
    · exact absurd rfl hij
  have hB := (thm_1_3_main3_b_proof M S E ![q₁, q₂] ![Complex.log q₁, Complex.log q₂] id
    (fun i => by fin_cases i; exact hq₁Alg; exact hq₂Alg)
    (fun i => by fin_cases i; exact hq₁Pos; exact hq₂Pos)
    (fun i => by fin_cases i; exact hq₁Lt; exact hq₂Lt)
    hPairAll hMax
    (fun i => by fin_cases i; exact Complex.exp_log hq₁Ne; exact Complex.exp_log hq₂Ne)).2
  -- Restrict algebraic independence to the 2-element subtuple ![J q₁, J q₂]
  let emb : Fin 2 → Unit ⊕ Fin 2 ⊕ (Fin 2 × Fin 3) :=
    ![Sum.inr (Sum.inr (0, ⟨0, by omega⟩)), Sum.inr (Sum.inr (1, ⟨0, by omega⟩))]
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [emb] at hij ⊢
  have hInd2 : AlgebraicIndependent Qbar ![M.J q₁, M.J q₂] := by
    have hcomp := hB.comp emb hemb_inj
    convert hcomp using 1
    ext i; fin_cases i <;> rfl
  exact hPne (algebraicIndependent_iff.mp hInd2 P hPzero)

lemma thm_1_3_main3_c_proof (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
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
        P = MvPolynomial.C κ * MvPolynomial.map (algebraMap ℤ Qbar) (M.Phi (e ^ 2 * a * b))) := by
  have hDep := not_multIndepPair_of_mvPoly_zero M S E hq₁Alg hq₂Alg hq₁Pos hq₁Lt hq₂Pos hq₂Lt
    hPirr.ne_zero hPzero
  rcases bertrand_coprime_primitive_level hq₁Pos hq₁Lt hq₂Pos hq₂Lt hDep with
    ⟨a, b, e, k, τ₁, τ₂, ha, hb, hcop, he, huniq, hepow, hemin, hH₁, hH₂, hqN₁, hqN₂, hprim, hdet, hmob⟩
  have hs_pos : 0 < e ^ 2 * a * b := by positivity
  have hPhi_zero_int : MvPolynomial.aeval ![M.J q₁, M.J q₂] (M.Phi (e ^ 2 * a * b)) = 0 := by
    have h1 : M.J q₁ = M.j τ₁ := by rw [← hqN₁, M.J_qNome τ₁ hH₁]
    have h2 : M.J q₂ = M.j τ₂ := by rw [← hqN₂, M.J_qNome τ₂ hH₂]
    rw [h1, h2]
    exact M.Phi_vanish (e ^ 2 * a * b) ![![((e * a : ℕ) : ℤ), -k], ![0, ((e * b : ℕ) : ℤ)]] τ₁ τ₂
      hs_pos hprim hdet hH₁ hH₂ hmob
  have hPhi_zero : MvPolynomial.aeval (R := Qbar) ![M.J q₁, M.J q₂]
      (MvPolynomial.map (algebraMap ℤ Qbar) (M.Phi (e ^ 2 * a * b))) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hPhi_zero_int
  have hTrans := J_transcendental_of_alg_nome M S E hq₁Alg hq₁Pos hq₁Lt
  have hprop := bivariate_irred_proportional_of_transcendental_root
    P (MvPolynomial.map (algebraMap ℤ Qbar) (M.Phi (e ^ 2 * a * b)))
    hPirr (M.Phi_irred_Qbar (e ^ 2 * a * b) hs_pos) (M.J q₁) (M.J q₂) hTrans hPzero hPhi_zero
  exact ⟨a, b, e, ha, hb, hcop, he, huniq, hepow, hemin, hprop⟩

lemma thm_1_3_main3_c_rat_proof (M : ClassicalModularTheory) (S : OpenAISchanuelInput)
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
        Pq = MvPolynomial.C κq * MvPolynomial.map (algebraMap ℤ ℚ) (M.Phi (e ^ 2 * a * b))) := by
  let PQbar : MvPolynomial (Fin 2) Qbar := MvPolynomial.map (algebraMap ℚ Qbar) Pq
  have hPQbar_ne : PQbar ≠ 0 := by
    intro h
    exact hPqirr.ne_zero
      (MvPolynomial.map_injective (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective (by simpa using h))
  have hPQbar_zero : MvPolynomial.aeval (R := Qbar) ![M.J q₁, M.J q₂] PQbar = 0 := by
    simpa [PQbar, MvPolynomial.aeval_map_algebraMap] using hPqzero
  have hDep := not_multIndepPair_of_mvPoly_zero M S E hq₁Alg hq₂Alg hq₁Pos hq₁Lt hq₂Pos hq₂Lt
    hPQbar_ne hPQbar_zero
  rcases bertrand_coprime_primitive_level hq₁Pos hq₁Lt hq₂Pos hq₂Lt hDep with
    ⟨a, b, e, k, τ₁, τ₂, ha, hb, hcop, he, huniq, hepow, hemin, hH₁, hH₂, hqN₁, hqN₂, hprim, hdet, hmob⟩
  have hs_pos : 0 < e ^ 2 * a * b := by positivity
  have hPhi_zero_int : MvPolynomial.aeval ![M.J q₁, M.J q₂] (M.Phi (e ^ 2 * a * b)) = 0 := by
    have h1 : M.J q₁ = M.j τ₁ := by rw [← hqN₁, M.J_qNome τ₁ hH₁]
    have h2 : M.J q₂ = M.j τ₂ := by rw [← hqN₂, M.J_qNome τ₂ hH₂]
    rw [h1, h2]
    exact M.Phi_vanish (e ^ 2 * a * b) ![![((e * a : ℕ) : ℤ), -k], ![0, ((e * b : ℕ) : ℤ)]] τ₁ τ₂
      hs_pos hprim hdet hH₁ hH₂ hmob
  have hTrans := J_transcendental_of_alg_nome M S E hq₁Alg hq₁Pos hq₁Lt
  have hprop := bivariate_rat_irred_proportional_of_transcendental_root
    Pq hPqirr (M.Phi (e ^ 2 * a * b)) (M.Phi_irred_Qbar (e ^ 2 * a * b) hs_pos)
    (M.J q₁) (M.J q₂) hTrans hPqzero hPhi_zero_int
  exact ⟨a, b, e, ha, hb, hcop, he, huniq, hepow, hemin, hprop⟩

/-! ## Corollary 1.4: Five classical constants simultaneously independent -/

lemma exp_two_pi_I_div_three_eq :
    Complex.exp (2 * Real.pi * Complex.I / 3) = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  have h : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr (fun ⟨n, hn⟩ => by
      have hle : n ≤ 2 := by nlinarith
      interval_cases n <;> norm_num at hn)
  simpa using h

lemma cor_1_4_five_constants_proof (M : ClassicalModularTheory) (L62 : OpenPaperLemma62 M)
    (E : Main1PaperEngine M) :
    AlgIndepQbar ![(Real.pi : ℂ), Complex.exp Real.pi, Complex.exp (Real.pi * Real.sqrt 3),
      Complex.Gamma (1 / 4), Complex.Gamma (1 / 3)] := by
  let ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hρ_eq : ρ = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := exp_two_pi_I_div_three_eq
  have hρ_quad : ρ ^ 2 + ((1 : ℚ) : ℂ) * ρ + ((1 : ℚ) : ℂ) = 0 := by
    rw [hρ_eq]
    push_cast
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2 * Complex.I_sq) + (-(1 / 4 : ℂ)) * hsq3
  have hI_CM : IsCM Complex.I := ⟨by simp [InH], 0, 1, by simp [Complex.I_sq]⟩
  have hρ_CM : IsCM ρ := by
    refine ⟨?_, 1, 1, hρ_quad⟩
    unfold InH
    rw [hρ_eq]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, Complex.ofReal_re]
    norm_num
  have hρ_Qbar : ρ ∈ Qbar := (cm_params_pos hρ_CM.1 hρ_quad).2.1
  -- Distinct CM fields: ℚ(i) ≠ ℚ(ρ)
  have hDist : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) ≠
      IntermediateField.adjoin ℚ ({ρ} : Set ℂ) := by
    intro heq
    -- Every element of ℚ(ρ) has the form a + b * ρ with a, b ∈ ℚ
    have hmem : Complex.I ∈ IntermediateField.adjoin ℚ ({ρ} : Set ℂ) := by
      rw [← heq]; exact IntermediateField.subset_adjoin ℚ _ rfl
    let Kρ : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ρ}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ - b₁ * b₂, ?_⟩
          push_cast
          linear_combination ((b₁ : ℂ) * (b₂ : ℂ)) * hρ_quad
        inv_mem' := by
          rintro x ⟨a, b, rfl⟩
          by_cases hx0 : (a : ℂ) + (b : ℂ) * ρ = 0
          · rw [hx0, inv_zero]; exact ⟨0, 0, by simp⟩
          · let d : ℚ := a ^ 2 - a * b + b ^ 2
            have hd_ne : (d : ℂ) ≠ 0 := by
              intro hd0
              have hdq : d = 0 := Rat.cast_eq_zero.mp hd0
              have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by
                dsimp [d] at hdq; linarith
              have hb0 : b = 0 := by nlinarith
              have ha0 : a = 0 := by nlinarith
              apply hx0; simp [ha0, hb0]
            refine ⟨(a - b) / d, -b / d, ?_⟩
            have hmul : (((a : ℂ) - (b : ℂ)) / (d : ℂ) + (-(b : ℂ) / (d : ℂ)) * ρ) *
                ((a : ℂ) + (b : ℂ) * ρ) = 1 := by
              field_simp [hd_ne]
              dsimp [d]; push_cast
              linear_combination -((b : ℂ) ^ 2) * hρ_quad
            have hinv : ((a : ℂ) + (b : ℂ) * ρ)⁻¹ =
                (((a : ℂ) - (b : ℂ)) / (d : ℂ) + (-(b : ℂ) / (d : ℂ)) * ρ) :=
              inv_eq_of_mul_eq_one_left hmul
            rw [hinv]; push_cast; ring
        algebraMap_mem' := fun q => ⟨q, 0, by simp⟩ }
    have hle_Kρ : IntermediateField.adjoin ℚ ({ρ} : Set ℂ) ≤ Kρ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, 1, by simp⟩
    rcases hle_Kρ hmem with ⟨a, b, hab⟩
    have him := congr_arg Complex.im hab
    rw [hρ_eq] at him
    simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
      Complex.I_im, Complex.neg_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im] at him
    norm_num at him
    have hb0 : b ≠ 0 := by
      intro hb; rw [hb] at him; norm_num at him
    have hrat3 : Real.sqrt 3 = ((2 / b : ℚ) : ℝ) := by
      push_cast
      have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb0
      field_simp [hbR]
      linarith
    exact irrational_sqrt_three ⟨2 / b, hrat3.symm⟩
  -- Linear independence of ![1, I, ρ] over ℚ
  have hLI : LinearIndependent ℚ (Fin.cons (1 : ℂ) (![Complex.I, ρ] : Fin 2 → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, mul_one] at hg
    rw [hρ_eq] at hg
    have him := congr_arg Complex.im hg
    have hre := congr_arg Complex.re hg
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ratCast_im, Complex.ratCast_re, Complex.I_im, Complex.I_re,
      Complex.neg_im, Complex.neg_re, Complex.div_ofReal_im, Complex.div_ofReal_re,
      Complex.one_im, Complex.one_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.zero_im, Complex.zero_re] at him hre
    norm_num at him hre
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hrat3 : Real.sqrt 3 = ((-2 * g 1 / g 2 : ℚ) : ℝ) := by
        push_cast
        have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
        field_simp [h2R]
        linarith
      exact irrational_sqrt_three ⟨-2 * g 1 / g 2, hrat3.symm⟩
    have hg1 : g 1 = 0 := by
      rw [hg2] at him
      simp only [Rat.cast_zero, zero_mul, add_zero] at him
      exact Rat.cast_eq_zero.mp him
    have hg0 : g 0 = 0 := by
      rw [hg2] at hre
      simp only [Rat.cast_zero, zero_mul, neg_zero, add_zero] at hre
      exact Rat.cast_eq_zero.mp hre
    intro i; fin_cases i <;> assumption
  -- Apply Theorem 1.3(a) with m = 0, c = 2, r = 2
  let τ' : Fin 2 → ℂ := ![Complex.I, ρ]
  have hMain3a := (thm_1_3_main3_a_proof M L62 E Fin.elim0 τ' τ'
    (fun a => Fin.elim0 a) (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
    (fun a => Fin.elim0 a)
    (fun b => by fin_cases b; exact hI_CM; exact hρ_CM)
    (fun b => by fin_cases b; exact I_mem_Qbar; exact hρ_Qbar)
    (fun b₁ b₂ hne => by
      fin_cases b₁ <;> fin_cases b₂
      · exact absurd rfl hne
      · exact hDist
      · exact hDist.symm
      · exact absurd rfl hne)
    hLI
    (fun x hx => by
      rcases hx with ⟨a, _⟩ | ⟨b, rfl⟩
      · exact Fin.elim0 a
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
    (fun x hx => Or.inr hx)).1
  -- The 5-tuple from Theorem 1.3(a) has trdeg = 5
  let src := Sum.elim (fun _ : Unit => (Real.pi : ℂ))
      (Sum.elim (fun ν : Fin 2 => qNome (τ' ν))
        (Sum.elim (fun p : Fin 0 × Fin 3 =>
            match p.2 with
            | ⟨0, _⟩ => M.E2 (Fin.elim0 p.1)
            | ⟨1, _⟩ => M.E4 (Fin.elim0 p.1)
            | ⟨2, _⟩ => M.E6 (Fin.elim0 p.1))
          (fun b : Fin 2 => if M.j (τ' b) ≠ 0 then M.E4 (τ' b) else M.E6 (τ' b))))
  have htrdeg5 : ((5 : ℕ) : Cardinal) ≤ trdegQbar (Set.range src) := by
    rw [trdegQbar_range_eq_of_algIndep src hMain3a, Cardinal.mk_fintype]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    norm_num
  -- Show all 5 values lie in Qbar(π, e^π, e^{π√3}, Γ(1/4), Γ(1/3))
  let target : Fin 5 → ℂ := ![(Real.pi : ℂ), Complex.exp Real.pi, Complex.exp (Real.pi * Real.sqrt 3),
    Complex.Gamma (1 / 4), Complex.Gamma (1 / 3)]
  apply algIndepQbar_of_isAlg_le_trdeg target (S := Set.range src)
  · rintro x ⟨idx, rfl⟩
    set K := IntermediateField.adjoin Qbar (Set.range target)
    have hπK : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨0, rfl⟩
    have hepK : Complex.exp Real.pi ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨1, rfl⟩
    have hep3K : Complex.exp (Real.pi * Real.sqrt 3) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨2, rfl⟩
    have hG4K : Complex.Gamma (1 / 4) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨3, rfl⟩
    have hG3K : Complex.Gamma (1 / 3) ∈ K := IntermediateField.subset_adjoin Qbar _ ⟨4, rfl⟩
    rcases idx with ⟨⟩ | (ν | (⟨a, _⟩ | b))
    · exact isAlgOverQbar_of_mem hπK
    · fin_cases ν
      · -- qNome I = exp(-2π) = (exp π)⁻¹ ^ 2
        have hqI : qNome Complex.I = (Complex.exp Real.pi)⁻¹ ^ 2 := by
          unfold qNome theta
          rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
          congr 1
          linear_combination (2 * (Real.pi : ℂ)) * Complex.I_sq
        change IsAlgOverQbar (Set.range target) (qNome Complex.I)
        rw [hqI]; exact isAlgOverQbar_of_mem (K.pow_mem (K.inv_mem hepK) 2)
      · -- qNome ρ = - (exp (π√3))⁻¹
        have hqρ : qNome ρ = -(Complex.exp (Real.pi * Real.sqrt 3))⁻¹ := by
          unfold qNome theta
          rw [hρ_eq, ← Complex.exp_neg]
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) =
              -((Real.pi : ℂ) * (Real.sqrt 3 : ℂ)) + (-(Real.pi : ℂ) * Complex.I) := by
            linear_combination ((Real.pi : ℂ) * (Real.sqrt 3 : ℂ)) * Complex.I_sq
          rw [harg, Complex.exp_add]
          have hneg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
            rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
          rw [hneg, mul_neg_one]
        change IsAlgOverQbar (Set.range target) (qNome ρ)
        rw [hqρ]; exact isAlgOverQbar_of_mem (K.neg_mem (K.inv_mem hep3K))
    · exact Fin.elim0 a
    · fin_cases b
      · change IsAlgOverQbar (Set.range target) (if M.j Complex.I ≠ 0 then M.E4 Complex.I else M.E6 Complex.I)
        rw [if_pos (by rw [M.j_I]; norm_num), M.E4_I]
        exact isAlgOverQbar_of_mem (K.div_mem (K.mul_mem (K.natCast_mem 3) (K.pow_mem hG4K 8))
          (K.mul_mem (K.pow_mem (K.natCast_mem 2) 6) (K.pow_mem hπK 6)))
      · change IsAlgOverQbar (Set.range target) (if M.j ρ ≠ 0 then M.E4 ρ else M.E6 ρ)
        rw [if_neg (by push Not; exact M.j_rho), M.E6_rho]
        exact isAlgOverQbar_of_mem (K.div_mem (K.mul_mem (K.natCast_mem 27) (K.pow_mem hG3K 18))
          (K.mul_mem (K.pow_mem (K.natCast_mem 2) 9) (K.pow_mem hπK 12)))
  · simpa using htrdeg5

end ModularSchanuel.Proofs
