import GeneratePatch
import JacCoverage

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

theorem generate_selected :
    ∃ f : Coeff × EqProjective → List Poly, Computable f ∧
      ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [Nonempty X]
        [AlgebraicGeometry.IsReduced X] {π : X ⟶ Sp k}
        (e : ProjectiveEmbedding π) (α : k) (c : Coeff) (q : EqProjective),
        c.Represents α → q.Encodes α e →
        (∀ i : Fin e.n, patchIndex c q = i.val →
          Ideal.span {p | p ∈ (f (c,q)).map (fun t => t.val α e.n)} = (e.patch i).ideal) ∧
        ∀ {n : ℕ}, SmoothN π n → ∀ (Ω : Type) [Field Ω] [Algebra k Ω],
          FullJacobian Ω e α c q n (f (c,q)) := by
  obtain ⟨g, hg, hs⟩ := generate_patch
  let f := fun t : Coeff × EqProjective => g (t.1, t.2.chart (patchIndex t.1 t.2))
  have hf : Computable f := hg.comp (Computable.fst.pair
    (EqProjective.primrec_chart.to_comp.comp Computable.snd
      (patchIndex_computable.comp Computable.fst Computable.snd)))
  refine ⟨f, hf, ?_⟩
  intro k _ _ X _ _ π e α c q hc hq
  have hspan : ∀ i : Fin e.n, patchIndex c q = i.val →
      Ideal.span {p | p ∈ (f (c,q)).map (fun t => t.val α e.n)} = (e.patch i).ideal := by
    intro i hi
    simp only [f, hi]
    exact hs (e.patch i) α c (q.chart i.val) hc (hq.chart i)
  refine ⟨hspan, ?_⟩
  intro n h Ω _ _
  refine fullJacobian_of_span h e α c q (f (c,q)) ?_ hspan
  obtain ⟨i, hi, hu⟩ := patchIndex_correct hc hq
  obtain ⟨F, inst, alg, y, hy, hm⟩ := patch_point (e.patch i) hu
  letI : Field F := inst
  letI : Algebra k F := alg
  have hr := patch_gradient_rank (e.patch i)
    (fun j : Fin (f (c,q)).length => ((f (c,q)).get j).val α e.n)
    ((val_span_range α e.n _).trans (hspan i hi)) y hy hm h
  exact (Nat.le_add_left n _).trans_eq hr

#print axioms generate_selected
end Q478.External
