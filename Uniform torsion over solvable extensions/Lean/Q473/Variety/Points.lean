import Q473.Variety.Basic
import Q473.Variety.Spec

/-! Geometric points and their canonical Galois action. -/

noncomputable section
namespace Q473.Variety.AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- The group of geometric points, evaluated on the spectrum of the algebraic closure. -/
abbrev Points := A.sections (geometricSpec K)

instance : DistribMulAction (Field.absoluteGaloisGroup K) A.Points where
  smul σ x := A.restrict (specAction σ) x
  one_smul x := by
    change A.restrict (specAction (1 : Field.absoluteGaloisGroup K)) x = x
    rw [specAction_one, restrict_id]
  mul_smul σ τ x := by
    change A.restrict (specAction (σ * τ)) x =
      A.restrict (specAction σ) (A.restrict (specAction τ) x)
    rw [specAction_mul, restrict_comp]
  smul_zero σ := (A.restrict (specAction σ)).map_zero
  smul_add σ x y := (A.restrict (specAction σ)).map_add x y

theorem smul_def (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    σ • x = A.restrict (specAction σ) x := rfl

end Q473.Variety.AbelianVariety
