import DimCorrect
import JacSelected

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3200000

theorem equation_input :
    ∃ f : Coeff × EqProjective → VolumeInput, Computable f ∧
      ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [Nonempty X]
        [AlgebraicGeometry.IsReduced X] {π : X ⟶ Sp k} {n : ℕ},
        SmoothN π n → ∀ (e : ProjectiveEmbedding π) (α : k) (c : Coeff) (q : EqProjective),
        c.Represents α → q.Encodes α e →
        (f (c,q)).1 = c ∧ (f (c,q)).2.1 = q ∧ (f (c,q)).Valid α e := by
  obtain ⟨g, hg, h⟩ := generate_selected
  let d := fun t : Coeff × EqProjective =>
    patchDimension (t.1, t.2.chart (patchIndex t.1 t.2), g t)
  have hd : Computable d := patchDimension_computable.comp
    (Computable.fst.pair ((EqProjective.primrec_chart.to_comp.comp Computable.snd
      (patchIndex_computable.comp Computable.fst Computable.snd)).pair hg))
  refine ⟨fun t => jacInput (t.1, t.2, d t, g t),
    jacInput_computable.comp (Computable.fst.pair (Computable.snd.pair (hd.pair hg))), ?_⟩
  intro k _ _ X _ _ π n hs e α c q hc hq
  obtain ⟨i, hi, hu⟩ := patchIndex_correct hc hq
  obtain ⟨hspan, hj⟩ := h e α c q hc hq
  have hdim : d (c,q) = n := by
    simp only [d, hi]
    exact (patchDimension_correct hs hc (hq.chart i) (g (c,q))
      ((val_span_range α e.n _).trans (hspan i hi)) hu).1
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [hdim]
  exact jacInput_valid hs e α c q _ hq.1 (hj hs (AlgebraicClosure k))

#print axioms equation_input

end Q478.External
