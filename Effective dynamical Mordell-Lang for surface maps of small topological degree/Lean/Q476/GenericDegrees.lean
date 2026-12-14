import Q476.GenericAxes
import Q476.GenericFinite
import Q476.GenericPair
import Q476.GenericLeading

namespace Q476.GenericDegrees
open Algo GeomLegalGraph GeomLegalChart GeomChartClosed GeomRankLimit GeomProjection
open scoped Q476.Algo.Zariski Pointwise

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

set_option maxHeartbeats 700000 in
theorem degrees (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j f)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (r : E) (hr : r ≠ 0) (action : ∀ i, MvPolynomial.aeval f (c i).toMv = r * φ (f i))
    (growth : Algo.MixedGrowth (Submodule.span L (Set.range f)) φ) :
    ∃ s : Algo.DegreeInput, s.J = d ∧ s.δ = Module.finrank φ.fieldRange E ∧
      GeomSelected.DegreeData s (Submodule.span L (Set.range f)) φ := by
  let A := Submodule.span L (Set.range f)
  let δ := Module.finrank φ.fieldRange E
  have hd : 1 ≤ δ := GenericFinite.positive f generates dim φ
  have hpoly := pairs g hirr hdom j least f source generates dim φ c hc r hr action
  have hbase := hpoly 0
  rw [initial] at hbase
  obtain ⟨S,base⟩ := GenericLeading.base (fun n : ℕ => Module.finrank L ↥(A ^ n)) hbase
  obtain ⟨D,hD,mixed,limit⟩ := growth
  let s : DegreeInput := ⟨D,δ,S,d,hD,hd,limit⟩
  refine ⟨s,rfl,rfl,rfl,base,?_⟩
  intro k hk
  have hj : f j = 1 := by
    have z := (source (MvPolynomial.X j - 1)).mpr (fun x _ hx => by simp [hx])
    simpa only [map_sub, MvPolynomial.aeval_X, map_one, sub_eq_zero] using z
  have one : (1 : E) ∈ A := by
    rw [← hj]
    exact Submodule.subset_span (Set.mem_range_self j)
  have gen : functionField A = ⊤ := by
    apply top_le_iff.mp
    rw [← generates]
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    exact (GeomFunctionField.functionField_le_iff.mp (le_refl _)) (Submodule.subset_span hz)
  letI : FiniteDimensional L A := Module.Finite.span_of_finite L (Set.finite_range f)
  have axes := GenericAxes.bounds A one gen (φ^k) (δ^k) (one_le_pow₀ hd)
    (GeomIterateRank.finrank_pow φ (δ := δ) rfl k)
  have diag := GenericLeading.diagonal (fun n : ℕ => Module.finrank L ↥(A ^ n))
    (mixedHilbert A φ k) S (δ^k) (D k) base axes (hpoly k) (mixed k hk)
  have eq : (fun n : ℕ => mixedHilbert A φ k n n) =
      fun n : ℕ => Module.finrank L ↥((A * A.map (φ ^ k).toLinearMap)^n) := by
    funext n
    exact congrArg (fun W : Submodule L E => Module.finrank L W)
      (mul_pow A (A.map (φ ^ k).toLinearMap) n).symm
  rw [eq] at diag
  exact diag

end Q476.GenericDegrees

