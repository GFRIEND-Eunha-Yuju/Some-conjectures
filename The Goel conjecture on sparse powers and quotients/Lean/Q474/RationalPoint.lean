import Q474.TotalBound

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta
namespace Q474
noncomputable section

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

abbrev ground (K : Type) [Field K] : IntermediateField K (AlgebraicClosure K) := ⊥

def extendPoint (x : Pt π (ground K)) : AlgPt π :=
  ⟨spMap (ground K).val.toRingHom ≫ x.val, by
    rw [Category.assoc, x.property]
    rw [← Spec.map_comp]
    rfl⟩

def rationalField (x : Pt π (ground K)) : FieldOfDefinition (extendPoint x) where
  F := ground K
  num := NumberField.of_module_finite K _
  finite := inferInstance
  desc := x
  extends_eq := rfl
  minimal _ _ _ := bot_le

theorem rationalDegree (x : Pt π (ground K)) :
    Module.finrank K (rationalField x).F ≤ 1 := by
  change Module.finrank K (ground K) ≤ 1
  rw [ground, IntermediateField.finrank_bot]

theorem rationalSupport (x : Pt π (ground K)) :
    supp (extendPoint x).val = (Comparison.schemePoint x).support := by
  exact (Comparison.schemePoint x).support_map (ground K).val.toRingHom

end
end Q474
