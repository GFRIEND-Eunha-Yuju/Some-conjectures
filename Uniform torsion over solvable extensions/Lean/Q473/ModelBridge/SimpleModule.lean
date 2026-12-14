import Q473.ModelBridge.SimpleOrder
import Q473.ModelBridge.OrderModule

/-! Rational homology coordinates for a simple factor. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

def simpleMatrixAction {O : Type} [Ring O] {n : ℕ}
    (ρ : O →+* Matrix (Fin n) (Fin n) ℤ) : O →+* Module.End ℚ (Fin n → ℚ) := by
  let inclusion : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  let A := inclusion.comp ρ
  exact {
    toFun := fun x => Matrix.toLin' (A x)
    map_zero' := by rw [map_zero, map_zero]
    map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
    map_add' := fun x y => by rw [map_add, map_add]
    map_mul' := fun x y => by rw [map_mul, Matrix.toLin'_mul]; rfl }

variable {K : Type} [Field K] {A : AbelianVariety K}

/-- A simple geometric factor with its map into the original variety. -/
structure GeometricSimpleFactor (A : AbelianVariety K) where
  B : AbelianVariety (AlgebraicClosure K)
  simple : SimpleOverClosure B
  f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points
  rep : RepresentedHom B A (geometricSpec K).hom f
  nonzero : f ≠ 0

/-- The centre, the rational endomorphism algebra, and its action on
the rational coordinates of the given geometric factor. -/
structure SimpleCoordinates {L : Type} [Field L] (B : AbelianVariety L) where
  D : Type
  [division : DivisionRing D]
  [zeroChar : CharZero D]
  embed : ↥(simpleOrder B) →+* D
  injective : Function.Injective embed
  den : ∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : simpleOrder B, embed r = (n : D) * x
  action : D →+* Module.End ℚ (Fin (2 * B.dim) → ℚ)
  F : Type
  [field : Field F]
  [number : NumberField F]
  [algebra : Algebra F D]
  [finite : FiniteDimensional F D]
  s : ℕ
  square : Module.finrank F D = s ^ 2
  splits : ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E],
    Nonempty ((E ⊗[ℚ] D) ≃ₐ[E] (Fin (Module.finrank ℚ F) → Matrix (Fin s) (Fin s) E))

attribute [instance] SimpleCoordinates.division SimpleCoordinates.zeroChar
  SimpleCoordinates.field SimpleCoordinates.number SimpleCoordinates.algebra SimpleCoordinates.finite

def GeometricSimpleFactor.toData (X : GeometricSimpleFactor A) (R : SimpleCoordinates X.B) :
    SimpleData A := by
  letI : Module R.D (Fin (2 * X.B.dim) → ℚ) := Module.compHom _ R.action
  letI : FiniteDimensional R.D (Fin (2 * X.B.dim) → ℚ) :=
    Module.Finite.of_restrictScalars_finite ℚ R.D _
  exact {
    B := X.B
    simple := X.simple
    f := X.f
    rep := X.rep
    nonzero := X.nonzero
    F := R.F
    D := R.D
    s := R.s
    square := R.square
    O := ↥(simpleOrder X.B)
    act := (simpleOrder X.B).subtype
    faithful := fun _ _ h => Subtype.ext h
    represented := simpleOrder_represented X.B
    ι := R.embed
    injective := R.injective
    den := R.den
    V := Fin (2 * X.B.dim) → ℚ
    homology := by simp }

theorem GeometricSimpleFactor.toData_splits (X : GeometricSimpleFactor A)
    (R : SimpleCoordinates X.B) : (X.toData R).AlgebraSplits :=
  R.splits

end Q473.ModelBridge
