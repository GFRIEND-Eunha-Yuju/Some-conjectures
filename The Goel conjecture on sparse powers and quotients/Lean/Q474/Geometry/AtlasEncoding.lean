import Q474.Geometry.AtlasPatch
import Q474.Decision.PrimitiveCoeff

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section
variable {K : Type} [Field K] {X : SchFT K} (c : AGChart X)

theorem atlasPatch_encoding (a : K) (ps : List Poly)
    (hp : ps.map (fun p => p.val a c.P.n) = c.P.eqns.rels) :
    EqPatch.Encodes (c.P.n,ps) a (atlasPatch c) := by
  refine ⟨rfl,fun {F} _ _ xs => ?_⟩
  by_cases hl : xs.length = c.P.n
  swap
  · refine iff_of_false (fun h => hl h.1) ?_
    rintro ⟨x,_,_,rfl⟩
    exact hl ((atlasPatch c).length_coord x)
  obtain ⟨v,rfl⟩ : ∃ v : Fin c.P.n → F, List.ofFn v = xs := by
    rw [← hl]
    exact ⟨_,List.ofFn_get xs⟩
  have hh : EqPatch.Holds (c.P.n,ps) (algebraMap K F a) (List.ofFn v) ↔
      c.P.eqns.Solves (algebraMap K F) v := by
    unfold EqPatch.Holds Eqns.Solves
    rw [← hp,List.forall_mem_map,List.length_ofFn]
    exact (and_iff_right rfl).trans (by simp only [Poly.eval_ofFn]; rfl)
  rw [hh,← c.P.exists_pt_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨c.f.hom.pt y,(c.f.pt_over y).trans h,
      (Scheme.pt.mem_range_pt_iff ..).mp ⟨y,rfl⟩,
      congrArg List.ofFn (atlasPatch_ev c y)⟩
  · rintro ⟨x,h,hx,he⟩
    obtain ⟨y,rfl⟩ := (Scheme.pt.mem_range_pt_iff c.f.hom x).mpr hx
    refine ⟨y,(c.f.pt_over y).symm.trans h,?_⟩
    exact (atlasPatch_ev c y).symm.trans (List.ofFn_inj.mp he)

end
end Q474.Geometry
