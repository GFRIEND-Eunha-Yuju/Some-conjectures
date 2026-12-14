import Q476.GenericPositive
import Q476.GenericDegrees

namespace Q476.Algo

open Filter Topology GeomProjection
open scoped Pointwise Q476.Algo.Zariski

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- Mixed hyperplane degree of the graph, computed as the stable mixed
difference of its bihomogeneous Hilbert function. -/
noncomputable def graphDegree (A : Submodule L E) (φ : E →ₐ[L] E) (k : ℕ) : ℕ :=
  limUnder atTop fun n : ℕ =>
    mixedHilbert A φ k (n+1) (n+1) + mixedHilbert A φ k n n -
      (mixedHilbert A φ k (n+1) n + mixedHilbert A φ k n (n+1))

def DegreeGap (A : Submodule L E) (φ : E →ₐ[L] E) : Prop :=
  ∃ dyn : ℝ, (Module.finrank φ.fieldRange E : ℝ) < dyn ∧
    Tendsto (fun k : ℕ => (graphDegree A φ k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 dyn)

theorem graphDegree_spec (A : Submodule L E) [FiniteDimensional L A]
    (one : (1 : E) ∈ A) (gen : functionField A = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E) (k : ℕ)
    (poly : GenericQuadratic.PolynomialLaw (mixedHilbert A φ k)) :
    1 ≤ graphDegree A φ k ∧ ∀ᶠ n : ℕ in atTop,
      mixedHilbert A φ k (n+1) (n+1) + mixedHilbert A φ k n n =
      mixedHilbert A φ k (n+1) n + mixedHilbert A φ k n (n+1) + graphDegree A φ k := by
  obtain ⟨D,pos,diff⟩ := GenericPositive.has_mixed A one gen dim φ k poly
  have eq : graphDegree A φ k = D := by
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [diff] with n hn
    rw [hn, Nat.add_sub_cancel_left]
  rw [eq]
  exact ⟨pos,diff⟩

theorem mixedGrowth_of_gap [DecidableEq L] {d t : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) L)} {components : Fin t → DNF (Fin d) L}
    (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j f)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (r : E) (hr : r ≠ 0) (action : ∀ i, MvPolynomial.aeval f (c i).toMv = r * φ (f i))
    (gap : DegreeGap (Submodule.span L (Set.range f)) φ) :
    MixedGrowth (Submodule.span L (Set.range f)) φ := by
  let A := Submodule.span L (Set.range f)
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
  have spec (k : ℕ) := graphDegree_spec A one gen dim φ k
    (GenericDegrees.pairs g hirr hdom j least f source generates dim φ c hc r hr action k)
  exact ⟨graphDegree A φ, fun k => (spec k).1, fun k _ => (spec k).2, gap⟩

end Q476.Algo

