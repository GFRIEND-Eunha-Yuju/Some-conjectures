import PositiveDimensionTest
import PositiveFixedVolume

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External

namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800

def equationFixed (t : Coeff × EqProjective) : VolumeInput :=
  jacInput (t.1, t.2, selectedDimension t, generate_selected.choose t)

theorem equationFixed_computable : Computable equationFixed :=
  jacInput_computable.comp (Computable.fst.pair (Computable.snd.pair
    (selectedDimension_computable.pair generate_selected.choose_spec.1)))

@[simp] theorem equationFixed_coeff (t : Coeff × EqProjective) :
    (equationFixed t).1 = t.1 := rfl

@[simp] theorem equationFixed_eqs (t : Coeff × EqProjective) :
    (equationFixed t).2.1 = t.2 := rfl

theorem equationFixed_valid {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} [Smooth π]
    {e : ProjectiveEmbedding π} {α : k} {c : Coeff} {q : EqProjective}
    (hc : c.Represents α) (hq : q.Encodes α e) :
    VolumeInput.FixedValid (equationFixed (c,q)) α e := by
  obtain ⟨n,hs⟩ := exists_smoothN π
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  obtain ⟨hspan,hj⟩ := generate_selected.choose_spec.2 e α c q hc hq
  have hd : selectedDimension (c,q) = n := by
    simp only [selectedDimension, hi]
    exact (patchDimension_correct hs hc (hq.chart i) (generate_selected.choose (c,q))
      ((val_span_range α e.n _).trans (hspan i hi)) hu).1
  unfold equationFixed
  rw [hd]
  exact jacInput_fixed_valid hs e α c q _ hq.1 (hj hs (AlgebraicClosure k))

#print axioms equationFixed_computable
#print axioms equationFixed_valid
end
end Positive
