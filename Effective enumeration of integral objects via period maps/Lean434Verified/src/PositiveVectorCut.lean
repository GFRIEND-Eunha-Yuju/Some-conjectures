import EquationCut
import StandardPatch
import Mathlib.RingTheory.MvPolynomial.Tower

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta

namespace Q478.External

set_option synthInstance.maxSize 1600
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {e : ProjectiveEmbedding π} {α : K} {q : EqProjective} {p : Poly} {Z : Set X}

private theorem vector_eval_map {F : Type} [Field F] [Algebra K F]
    (r : Poly) (v : Fin e.n → K) :
    algebraMap K F (r.eval (algebraMap K K α) (List.ofFn v)) =
      r.eval (algebraMap K F α) (List.ofFn (fun i => algebraMap K F (v i))) := by
  rw [Poly.eval_ofFn, Poly.eval_ofFn]
  change (Algebra.ofId K F) (MvPolynomial.aeval v (r.val α e.n)) = _
  rw [MvPolynomial.comp_aeval_apply] <;> rfl

theorem positive_vector_cut (hq : q.Encodes α e)
    (hrat : ∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
      supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z)
    (hcut : ∀ {L : Type} [Field L] (x : X.pt L) (u : Fin e.n → L),
      e.HasCoordinates x u →
      (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0))
    {F : Type} [Field F] [Algebra K F] (u : Fin e.n → F)
    (hu : ∀ i, u i ∈ Set.range (algebraMap K F)) (i : Fin e.n) (hi : u i = 1)
    (hz : ∀ r ∈ q.2, r.eval (algebraMap K F α) (List.ofFn u) = 0) :
    p.eval (algebraMap K F α) (List.ofFn u) = 0 := by
  choose v hv using hu
  have he : (fun j => algebraMap K F (v j)) = u := funext hv
  have hmap (r : Poly) : algebraMap K F (r.eval (algebraMap K K α) (List.ofFn v)) =
      r.eval (algebraMap K F α) (List.ofFn u) := by
    rw [vector_eval_map (e := e), he]
  have hvi : v i = 1 := (algebraMap K F).injective (by rw [hv, hi, map_one])
  have hs : (q.chart i).Holds (algebraMap K K α) (List.ofFn v) := by
    simp only [EqProjective.chart, EqPatch.Holds, hq.1, List.length_ofFn, true_and,
      List.forall_mem_cons, Poly.eval_X_minus_one, sub_eq_zero]
    refine ⟨by simp [List.getElem?_ofFn, i.isLt, hvi], ?_⟩
    intro r hr
    apply (algebraMap K F).injective
    rw [hmap, hz r hr, map_zero]
  obtain ⟨x, hb, hx, hc⟩ := ((hq.chart i).2 _).mp hs
  obtain ⟨w, hw, hwv, _⟩ := standard_normalized (e := e) (i := i) hx
  have hy : x.hom ≫ π = 𝟙 _ := by
    have hh := congrArg Scheme.pt.hom hb
    change x.hom ≫ π = Spec.map (𝟙 (CommRingCat.of K)) at hh
    exact hh.trans (Spec.map_id _)
  have hm : (x.map (algebraMap K (AlgebraicClosure K))).support ∈ Z := hrat x.hom hy
  rw [Scheme.pt.support_map] at hm
  have hp := (hcut x w hw).mp hm
  rw [hb, Sp.toRingHom_pt, hwv, hc] at hp
  rw [← hmap, hp, map_zero]

#print axioms positive_vector_cut

end Q478.External
