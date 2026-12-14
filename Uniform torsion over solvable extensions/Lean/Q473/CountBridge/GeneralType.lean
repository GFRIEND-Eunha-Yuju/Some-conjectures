import Q473.CountBridge.Hereditary
import Q473.HeightBridge.AffineEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib

/-! # General type via regular pluricanonical forms on a smooth proper model -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge

variable {L : Type} [Field L] {Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency.types false

/-- A rational coefficient represents a regular pluricanonical form if locally
it is a regular multiple of a power of a top differential. At smooth points
one can take local coordinates for the functions in each determinant. -/
def CanonicalGrowthData [IsIntegral Z] (z : Z ⟶ ptSpec L) [Algebra L Z.functionField]
    (n : ℕ) (b : Basis (Fin (n+1)) Z.functionField Ω[Z.functionField⁄L]) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ V : Submodule L Z.functionField,
    FiniteDimensional L V ∧ c * (m : ℝ) ^ (n+1) ≤ Module.finrank L V ∧
    ∀ f ∈ V, ∀ p : Z, ∃ (a : Z.presheaf.stalk p) (g : Fin (n+1) → Z.presheaf.stalk p),
      f = algebraMap (Z.presheaf.stalk p) Z.functionField a *
        (b.det (fun i => KaehlerDifferential.D L Z.functionField
          (algebraMap (Z.presheaf.stalk p) Z.functionField (g i)))) ^ m

def CanonicalGrowth [IsIntegral Z] (z : Z ⟶ ptSpec L) : Prop :=
  ∃ _ : Algebra L Z.functionField,
    algebraMap L Z.functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ Z.germToFunctionField ⊤).hom ∧
    ∃ (n : ℕ) (b : Basis (Fin (n+1)) Z.functionField Ω[Z.functionField⁄L]) (c : ℝ),
      0 < c ∧ CanonicalGrowthData z n b c

structure SmoothGeneralType (z : Z ⟶ ptSpec L) : Prop where
  [integral : IsIntegral Z]
  positive : 0 < topologicalKrullDim Z
  smooth : Smooth z
  proper : IsProper z
  growth : CanonicalGrowth z

/-- Birationality over the ground field is recorded by a common dense open. -/
def GeneralType {T : Scheme.{0}} (τ : T ⟶ ptSpec L) : Prop :=
  ∃ (X : Scheme.{0}) (x : X ⟶ ptSpec L), SmoothGeneralType x ∧
    ∃ (U : Scheme.{0}) (i : U ⟶ T) (j : U ⟶ X),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ IsDominant i ∧ IsDominant j ∧
      i ≫ τ = j ≫ x

/-- The hereditary test is imposed only on positive-dimensional separated
integral varieties of finite type. -/
def generalTypeTest : VarietyProperty.{0} :=
  fun _ _ T τ => IsIntegral T → LocallyOfFiniteType τ → QuasiCompact τ →
    IsSeparated τ → 0 < topologicalKrullDim T → GeneralType τ

end Q473.CountBridge
