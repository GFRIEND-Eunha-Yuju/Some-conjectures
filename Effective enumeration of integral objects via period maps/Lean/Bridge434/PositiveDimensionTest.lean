import EquationInput
import JacSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped ENat

namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

def selectedDimension (t : Coeff × EqProjective) : ℕ :=
  patchDimension (t.1, t.2.chart (patchIndex t.1 t.2), generate_selected.choose t)

theorem selectedDimension_computable : Computable selectedDimension :=
  patchDimension_computable.comp
    (Computable.fst.pair ((EqProjective.primrec_chart.to_comp.comp Computable.snd
      (patchIndex_computable.comp Computable.fst Computable.snd)).pair
        generate_selected.choose_spec.1))

def dimensionTest (c : Coeff) (q : EqProjective) : Prop :=
  0 < selectedDimension (c,q)

@[effect] theorem can_dimension_test :
    Can (INPUT c : Coeff, INPUT q : EqProjective, getE (dimensionTest c q)) := by
  have hd := eff_iff_computable.mpr selectedDimension_computable
  unfold dimensionTest
  eff

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp k} [Smooth π] {e : ProjectiveEmbedding π}
  {α : k} {c : Coeff} {q : EqProjective}

theorem selectedDimension_eq (hc : c.Represents α) (hq : q.Encodes α e) :
    (selectedDimension (c,q) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨n,hs⟩ := exists_smoothN π
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  have hspan := (generate_selected.choose_spec.2 e α c q hc hq).1 i hi
  have hd : selectedDimension (c,q) = n := by
    simp only [selectedDimension, hi]
    exact (patchDimension_correct hs hc (hq.chart i) (generate_selected.choose (c,q))
      ((val_span_range α e.n _).trans hspan) hu).1
  rw [hd, π.dim_eq_iSup_rdim]
  simp only [hs.rdim, iSup_const]

theorem dimensionTest_iff (hc : c.Represents α) (hq : q.Encodes α e) :
    dimensionTest c q ↔ 0 < topologicalKrullDim X := by
  rw [← selectedDimension_eq hc hq]
  unfold dimensionTest
  simp

#print axioms can_dimension_test
#print axioms dimensionTest_iff
end
end Positive
