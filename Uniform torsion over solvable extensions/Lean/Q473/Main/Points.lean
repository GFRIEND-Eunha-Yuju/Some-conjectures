import Q473.Main.Representation
import Q473.Fields.Points
import Q473.Variety.Points
import Q473.Variety.CM

noncomputable section
namespace Q473.Main
open Q473.Fields Q473.Variety

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

abbrev Gal (K : Type) [Field K] := Field.absoluteGaloisGroup K

def action (σ : Gal K) : A.Points ≃+ A.Points where
  toFun x := σ • x
  invFun x := σ⁻¹ • x
  left_inv x := inv_smul_smul σ x
  right_inv x := smul_inv_smul σ x
  map_add' x y := smul_add σ x y

def torsionOver (L : IntermediateField K (AlgebraicClosure K)) : AddSubgroup A.Points :=
  fixedTorsion (action A) L.fixingSubgroup

theorem derived_fixes_point {h : ℕ} (x : A.Points)
    (hx : x ∈ torsionOver A (solvableLayer K h)) :
    fixedAt (action A) h x :=
  fun σ hσ => hx.1 σ (derivedSeries_le_layer_fixingSubgroup K h hσ)

theorem solvable_fixes_point (x : A.Points)
    (ho : IsOpen {σ : Gal K | σ • x = x})
    (hx : x ∈ torsionOver A (solvableClosure K)) :
    ∃ h, fixedAt (action A) h x := by
  obtain ⟨h, he⟩ := exists_level_fixing_of_open K ho hx.1
  exact ⟨h, fun σ hσ => he σ (derivedSeries_le_layer_fixingSubgroup K h hσ)⟩

end Q473.Main


