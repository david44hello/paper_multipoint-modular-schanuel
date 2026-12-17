/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Core definitions for Multi-Point Modular Schanuel and Bertrand's Conjectures

Concrete definitions over `ℂ`, `ℚ`, `ℤ`, and the subfield `Qbar : IntermediateField ℚ ℂ`
of complex algebraic numbers, matching Sections 1--6 of the paper.
-/

@[expose] public section

noncomputable section

namespace ModularSchanuel

/-- The subfield `Qbar ⊆ ℂ` of complex numbers algebraic over `ℚ`. -/
def Qbar : IntermediateField ℚ ℂ where
  carrier := {z : ℂ | IsAlgebraic ℚ z}
  mul_mem' := fun ha hb => ha.mul hb
  one_mem' := isAlgebraic_one
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := isAlgebraic_zero
  algebraMap_mem' := fun q => isAlgebraic_algebraMap q
  inv_mem' := fun _ ha => ha.inv

lemma mem_Qbar_iff (z : ℂ) : z ∈ Qbar ↔ IsAlgebraic ℚ z := Iff.rfl

/-- The fundamental period constant `θ := 2πi`. -/
def theta : ℂ := 2 * Real.pi * Complex.I

/-- The nome map `q(τ) := exp(2πi τ) = exp(θ τ)`. -/
def qNome (τ : ℂ) : ℂ := Complex.exp (theta * τ)

/-- Upper half-plane predicate `τ ∈ ℍ` (`Im(τ) > 0`). -/
def InH (τ : ℂ) : Prop := 0 < τ.im

/-- Transcendence degree over `Qbar` of the subfield `Qbar(S) ⊆ ℂ`. -/
def trdegQbar (S : Set ℂ) : Cardinal :=
  Algebra.trdeg Qbar (IntermediateField.adjoin Qbar S)

/-- Algebraic independence of a family of complex numbers over `Qbar`. -/
def AlgIndepQbar {ι : Type*} (f : ι → ℂ) : Prop :=
  AlgebraicIndependent Qbar f

/-- `z` is algebraic over `Qbar(S)`. -/
def IsAlgOverQbar (S : Set ℂ) (z : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin Qbar S) z

/-- Two generating sets `S, T ⊆ ℂ` determine the same algebraic closure over `Qbar`. -/
def SameAlgClosureQbar (S T : Set ℂ) : Prop :=
  ∀ z : ℂ, IsAlgOverQbar S z ↔ IsAlgOverQbar T z

/-- Rational Möbius action `(aτ + b) / (cτ + d)` of a `2 × 2` rational matrix. -/
def mobiusAct (M : Matrix (Fin 2) (Fin 2) ℚ) (τ : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ))

/-- Integer Möbius action `(aτ + b) / (cτ + d)` of a `2 × 2` integer matrix. -/
def mobiusActInt (M : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ))

/-- Two points `τ₁, τ₂` are isogenous (in the same `GL₂⁺(ℚ)`-orbit). -/
def IsIsogenous (τ₁ τ₂ : ℂ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℚ, 0 < M.det ∧ τ₂ = mobiusAct M τ₁

/-- Complex multiplication (`CM`): `τ ∈ ℍ` generates an imaginary quadratic field over `ℚ`. -/
def IsCM (τ : ℂ) : Prop :=
  InH τ ∧ ∃ u v : ℚ, τ ^ 2 + (u : ℂ) * τ + (v : ℂ) = 0

/-- The set of distinct non-CM `GL₂⁺(ℚ)`-orbits represented by `τ : Fin n → ℂ`. -/
def nonCMOrbits {n : ℕ} (τ : Fin n → ℂ) : Set (Set ℂ) :=
  {O : Set ℂ | ∃ i : Fin n, ¬ IsCM (τ i) ∧ O = {w : ℂ | IsIsogenous (τ i) w}}

/-- Number `m` of distinct non-CM `GL₂⁺(ℚ)`-orbits spanned by `τ`. -/
def countNonCMOrbits {n : ℕ} (τ : Fin n → ℂ) : ℕ :=
  (nonCMOrbits τ).ncard

/-- The set of distinct CM imaginary quadratic fields represented by `τ : Fin n → ℂ`. -/
def cmFields {n : ℕ} (τ : Fin n → ℂ) : Set (IntermediateField ℚ ℂ) :=
  {K : IntermediateField ℚ ℂ | ∃ i : Fin n, IsCM (τ i) ∧ K = IntermediateField.adjoin ℚ {τ i}}

/-- Number `c` of distinct CM imaginary quadratic fields spanned by `τ`. -/
def countCMFields {n : ℕ} (τ : Fin n → ℂ) : ℕ :=
  (cmFields τ).ncard

/-- Distinct CM fields represented by `τ_k` with `j(τ_k) ∉ {0, 1728}`. -/
def cmFieldsStar (j : ℂ → ℂ) {n : ℕ} (τ : Fin n → ℂ) : Set (IntermediateField ℚ ℂ) :=
  {K : IntermediateField ℚ ℂ |
    ∃ i : Fin n, IsCM (τ i) ∧ j (τ i) ≠ 0 ∧ j (τ i) ≠ 1728 ∧
      K = IntermediateField.adjoin ℚ {τ i}}

/-- Number `c*` of distinct CM fields with `j(τ_k) ∉ {0, 1728}`. -/
def countCMFieldsStar (j : ℂ → ℂ) {n : ℕ} (τ : Fin n → ℂ) : ℕ :=
  (cmFieldsStar j τ).ncard

/-- Toric `ℚ`-rank `r := dim_ℚ span_ℚ(1, τ₁,...,τₙ, z₁/(2πi),...,zₛ/(2πi)) - 1`. -/
def toricRank {n s : ℕ} (τ : Fin n → ℂ) (z : Fin s → ℂ) : ℕ :=
  Module.finrank ℚ
    (Submodule.span ℚ (insert (1 : ℂ) (Set.range τ ∪ Set.range (fun k => z k / theta)))) - 1

/-- Two nonzero complex numbers are multiplicatively independent: `q₁^a q₂^b = 1 → a = b = 0`. -/
def MultIndepPair (q₁ q₂ : ℂ) : Prop :=
  ∀ a b : ℤ, q₁ ^ a * q₂ ^ b = 1 → a = 0 ∧ b = 0

/-- A tuple `q : Fin r → ℂ` is multiplicatively independent over `ℤ`. -/
def MultIndepTuple {r : ℕ} (q : Fin r → ℂ) : Prop :=
  ∀ e : Fin r → ℤ, (∏ i : Fin r, (q i) ^ (e i)) = 1 → ∀ i, e i = 0

/-- A subtuple `q ∘ idx` (`idx : Fin r → Fin m`) is a maximal multiplicatively independent subtuple
of `q : Fin m → ℂ`: it is multiplicatively independent and every `q j` satisfies a nontrivial
power relation with it. -/
def IsMaxMultIndepSubtuple {m r : ℕ} (q : Fin m → ℂ) (idx : Fin r → Fin m) : Prop :=
  Function.Injective idx ∧
  MultIndepTuple (q ∘ idx) ∧
  ∀ j : Fin m, ∃ (d : ℤ) (e : Fin r → ℤ), d ≠ 0 ∧ (q j) ^ d = ∏ k : Fin r, (q (idx k)) ^ (e k)

/-- A `2 × 2` integer matrix is primitive if the gcd of its four entries is `1`. -/
def IsPrimitiveMat2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Int.gcd (M 0 0) (Int.gcd (M 0 1) (Int.gcd (M 1 0) (M 1 1))) = 1

/-- Legendre short Weierstrass invariants `g₂(λ), g₃(λ), Δ_Leg(λ), j_Leg(λ)` (Section 2.1). -/
def g2Leg (lam : ℂ) : ℂ := (4 / 3 : ℂ) * (lam ^ 2 - lam + 1)

def g3Leg (lam : ℂ) : ℂ := (4 / 27 : ℂ) * (lam - 2) * (2 * lam - 1) * (lam + 1)

def deltaLeg (lam : ℂ) : ℂ := g2Leg lam ^ 3 - 27 * g3Leg lam ^ 2

def jLeg (lam : ℂ) : ℂ := 1728 * g2Leg lam ^ 3 / deltaLeg lam

/-- Semidirect product element `(a, t, b_ab, b_tor)` of the ambient group
`M_amb(F) = G_amb(F) ⋉ (V_ab ⊕ F^r)` over a field `F` (Section 2.2 & Lemma 3.2). -/
structure AmbElem (F : Type*) (N : ℕ) (bTot r : ℕ) where
  a : Fin N → Matrix (Fin 2) (Fin 2) F
  t : F
  bAb : Fin bTot → (Fin 2 → F)
  bTor : Fin r → F

/-- Block action `a_ab` assigning each split-path slot `k : Fin bTot` to its elliptic factor
`slot k : Fin N`. -/
def ambMul {F : Type*} [CommRing F] {N bTot r : ℕ} (slot : Fin bTot → Fin N)
    (x y : AmbElem F N bTot r) : AmbElem F N bTot r where
  a := fun i => x.a i * y.a i
  t := x.t * y.t
  bAb := fun k => x.bAb k + Matrix.mulVec (x.a (slot k)) (y.bAb k)
  bTor := fun ν => x.bTor ν + x.t * y.bTor ν

/-- Identity element `1 = (I₂, ..., I₂, 1, 0, 0)` of `AmbElem`. -/
def ambOne {F : Type*} [CommRing F] {N bTot r : ℕ} : AmbElem F N bTot r where
  a := fun _ => 1
  t := 1
  bAb := fun _ => 0
  bTor := fun _ => 0

/-- Central weight dilation `c₀ = (2I₂, ..., 2I₂, 4)` in `G_amb(F)` (Lemma 3.2). -/
def ambWeightDilation {F : Type*} [CommRing F] {N bTot r : ℕ}
    (v₀ : Fin bTot → (Fin 2 → F)) (w₀ : Fin r → F) : AmbElem F N bTot r where
  a := fun _ => (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F)
  t := 4
  bAb := v₀
  bTor := w₀

/-- Explicit inverse in `AmbElem F` when every `a i` is invertible and `t ≠ 0`. -/
def ambInv {F : Type*} [Field F] {N bTot r : ℕ} (slot : Fin bTot → Fin N)
    (x : AmbElem F N bTot r) : AmbElem F N bTot r where
  a := fun i => (x.a i)⁻¹
  t := x.t⁻¹
  bAb := fun k => -(Matrix.mulVec (x.a (slot k))⁻¹ (x.bAb k))
  bTor := fun ν => -(x.t⁻¹ * x.bTor ν)

end ModularSchanuel
