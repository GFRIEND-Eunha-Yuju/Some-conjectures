import Q476.GenericQuadratic
import Q476.AlgoMixed

namespace Q476.GenericDegrees
open Algo GeomLegalGraph GeomLegalChart GeomChartClosed GeomRankLimit GeomProjection
open scoped Q476.Algo.Zariski Pointwise

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

set_option maxHeartbeats 500000 in
theorem pairs (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j f)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (r : E) (hr : r ≠ 0) (action : ∀ i, MvPolynomial.aeval f (c i).toMv = r * φ (f i))
    (k : ℕ) :
    GenericQuadratic.PolynomialLaw (mixedHilbert (Submodule.span L (Set.range f)) φ k) := by
  have generic := GeomGenericAssembly.generic g k j hirr hdom least f source φ c hc r hr action
  obtain ⟨η,hη,h0,h1,_⟩ := GeomGenericGraph.exists_embedding g k j f φ generic
  let ι : chart g k j → legal g k := Subtype.val
  have poly := GenericQuadratic.polynomial (ringOfGraph g ι)
    (fun i => coord g ι (Sum.inl ⟨0,i⟩)) (fun i => coord g ι (Sum.inr i))
    η hη dim j
  have eq : (Submodule.span L (Set.range f)).map (φ^k).toLinearMap =
      Submodule.span L (Set.range (fun i => (φ^k) (f i))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have first : (fun i => η (coord g ι (Sum.inl ⟨0,i⟩))) = f := funext h0
  have next : (fun i => η (coord g ι (Sum.inr i))) = fun i => (φ^k) (f i) := funext h1
  rw [first,next] at poly
  unfold mixedHilbert
  rw [eq]
  exact poly

theorem initial (A : Submodule L E) (φ : E →ₐ[L] E) :
    mixedHilbert A φ 0 = fun i j : ℕ => Module.finrank L ↥(A^(i+j)) := by
  funext i j
  have he : (φ ^ 0).toLinearMap = LinearMap.id := by ext; rfl
  rw [mixedHilbert, he, Submodule.map_id, pow_add]

end Q476.GenericDegrees

