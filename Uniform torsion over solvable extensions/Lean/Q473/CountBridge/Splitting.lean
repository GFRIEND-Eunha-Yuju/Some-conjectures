import Q473.CountBridge.Controlled
import Q473.CountBridge.Branches
import Q473.CountBridge.GeomFibers

/-! # The two geometric inputs in the fibre-power argument

Splitting only concerns finite-type morphisms. It is independent of the
subvariety criterion, of the targets, and of all rational-point conditions.
The fibre-power input applies only to a smooth stratum of positive relative
dimension with geometrically irreducible fibres. -/

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k]

structure Piece (P : Problem k) (r : ℕ) where
  A : Scheme.{u}
  B : Scheme.{u}
  X : Scheme.{u}
  affine : IsAffine A
  π : B ⟶ A
  finite : AlgebraicGeometry.IsFinite π
  x : X ⟶ B
  j : X ⟶ P.X
  a : A ⟶ P.B
  sourceImm : IsPreimmersion j
  baseImm : IsPreimmersion a
  liftsOver : j ≫ P.x = x ≫ π ≫ a
  sourceRange : Set.range j ⊆ P.locus
  baseRange : Set.range a ⊆ P.parameters
  model : AlgebraicGeometry.IsFinite x ∨
    ∃ e : ℕ, 0 < e ∧ e < r ∧ Smooth x ∧ SmoothOfRelativeDimension e x ∧
      GeometricallyIrreducible x ∧ IsAffine X ∧ Smooth (π ≫ a ≫ P.β) ∧
      IrreducibleSpace B

structure LocalPieces (P : Problem k) (r : ℕ) (V : Set P.parameters) where
  N : ℕ
  pieces : Fin N → Piece P r
  baseCover : ∀ t ∈ V, ∀ i, t.val ∈ Set.range (pieces i).a
  cover : ∀ t ∈ V, ∀ x ∈ P.locus, P.x x = t.val →
    ∃ i, x ∈ Set.range (pieces i).j

def GeometricSplitting (k : Type u) [Field k] : Prop :=
  ∀ (P : Problem k), LocallyOfFiniteType P.β → QuasiCompact P.β →
    LocallyOfFiniteType P.x → QuasiCompact P.x →
    (IsOpen P.parameters ∨ IsClosed P.parameters) → IsClosed P.locus →
    ∀ r d, P.rankBelow r d →
    ∀ Z : Set P.parameters, IsClosed Z → IsIrreducible Z →
    ∃ U : Set P.parameters, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      Nonempty (LocalPieces P r (Z ∩ U))

def FiberPowerInput (k : Type u) [Field k] (good : VarietyProperty.{u})
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) : Prop :=
  ∀ (X B : Scheme.{u}) (x : X ⟶ B) (β : B ⟶ ptSpec k),
    IsAffine X → IsAffine B → Smooth β → GeometricallyIrreducible β →
    ∀ e : ℕ, 0 < e → SmoothOfRelativeDimension e x → GeometricallyIrreducible x →
    (onParameters x β Set.univ).goodFibers good → Nonempty (PowerMap x β target)

end Q473.CountBridge
