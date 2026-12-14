import Q476.GeomGenericSource

namespace Q476.GenericMiddle

open Algo GeomLegalGraph GeomLegalChart GeomGenericSource MvPolynomial
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem dense_image (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j) :
    g.surface ⊆ closure (definedValue charts '' (Subtype.val '' (chart g 1 j))) := by
  obtain ⟨⟨u, _⟩, _, dense⟩ := chart_of_least g 1 hirr hdom j least
  have hsource : g.surface ⊆ closure (Subtype.val '' (chart g 1 j)) := by
    refine (legal_dense g 1 hirr.2 ⟨u.val, u.property⟩).trans (closure_minimal ?_ isClosed_closure)
    intro x hx
    exact continuous_subtype_val.continuousWithinAt.mem_closure_image (dense ⟨x,hx⟩)
  have sub : Subtype.val '' (chart g 1 j) ⊆ g.surface ∩ atlasDomain charts := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property.1.2.1
  refine hdom.trans (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x,hx,rfl⟩
  exact ((g.continuous x hx).mono sub).mem_closure_image (hsource hx.1)

theorem test (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j)
    (f : Fin d → E) (source : Generic g j f) (p : MvPolynomial (Fin d) L) :
    aeval f p = 0 ↔ ∀ z : chart g 1 j, eval (middle g 1 z.val) p = 0 := by
  rw [source p]
  constructor
  · intro h z
    exact h _ (g.maps z.val.property.1.2.1) z.property.2
  · intro h x hx hj
    obtain ⟨n,q,hq,eq⟩ := unit_form j p
    have sub : definedValue charts '' (Subtype.val '' (chart g 1 j)) ⊆
        {y : NormalPoint L d | eval y.val q = 0} := by
      rintro _ ⟨_, ⟨z,hz,rfl⟩,rfl⟩
      exact (eq _ hz.2).trans (h ⟨z,hz⟩)
    exact (eq x.val hj).symm.trans
      (closure_minimal sub (isClosed_homogeneous_zero hq) (dense_image g hirr hdom j least hx))

end Q476.GenericMiddle

