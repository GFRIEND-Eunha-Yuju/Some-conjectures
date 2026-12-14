import Q476.GeomUnitGeneric
import Q476.GeomLocalValuation
import Q476.GeomImageTrdeg
import Q476.GeomRankAssembly

/-! Specialization of the field degree from the graph to one curve. -/

namespace Q476.GeomCurveRank

open Algo MvPolynomial GeomUnitGeneric
open scoped Pointwise

universe u

variable {L E M : Type u} [Field L] [Field E] [Field M] [Algebra L E] [Algebra L M]
    [IsAlgClosed L] {d : ℕ}

theorem estimate (S : Set (NormalPoint L d)) (localVal : GeomLocalValuation.Condition S)
    (f : Fin d → E) (hf : Homogeneous S f) (j₀ : Fin d) (hf₀ : f j₀ = 1)
    (gen : IntermediateField.adjoin L (Set.range f) = ⊤)
    (hE : Algebra.trdeg L E = 2)
    (φ : E →ₐ[L] E) (hpos : 0 < Module.finrank φ.fieldRange E)
    (X : Set (NormalPoint L d)) (sub : X ⊆ S)
    (i j : Fin d) (hi : ∃ z ∈ S, z.val i ≠ 0) (hj : ∃ z ∈ S, z.val j ≠ 0)
    (unitX : ∀ z ∈ X, z.val i = 1)
    (u v : Fin d → M) (hM : Algebra.trdeg L M = 1) (hv : v j = 1)
    (gen' : IntermediateField.adjoin L (Set.range u) = ⊤)
    (rel : ∀ p : MvPolynomial (Fin d) L, aeval u p = 0 ↔ ∀ z : X, eval z.val.val p = 0)
    (P : Fin d → MvPolynomial (Fin d) L)
    {m : ℕ} (hp : ∀ t, (P t).IsHomogeneous m)
    (a : E) (he : ∀ t, aeval f (P t) = a * φ (f t))
    (den : aeval u (P j) ≠ 0) (eq : ∀ l, aeval u (P l) = aeval u (P j) * v l) :
    Submodule.span L (Set.range v) = 1 ∨
      0 < Module.finrank (IntermediateField.adjoin L (Set.range v)) M ∧
      Module.finrank (IntermediateField.adjoin L (Set.range v)) M ≤
        Module.finrank φ.fieldRange E := by
  rcases GeomImageTrdeg.span_eq_one_or_trdeg_eq_one L v j hv hM with hc|htr
  · exact Or.inl hc
  right
  let x := ratios f i
  let y := ratios (fun t => φ (f t)) j
  have hfi := nonzero S f hf i hi
  have hfj := nonzero S f hf j hj
  have hx : Homogeneous S x := change_chart S f hf (1 : E →ₐ[L] E) i hfi
  have hy : Homogeneous S y := change_chart S f hf φ j hfj
  have yu : y j = 1 := div_self ((map_ne_zero_iff φ φ.injective).mpr hfj)
  have ft : Algebra.FiniteType L (Algebra.adjoin L (Set.range y)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range y)
  have noeth : IsNoetherianRing (Algebra.adjoin L (Set.range y)) :=
    Algebra.EssFiniteType.isNoetherianRing L _
  have field_eq : IntermediateField.adjoin L (Set.range y) = φ.fieldRange :=
    GeomAffineRatios.adjoin_ratios f j₀ hf₀ gen φ j hfj
  have pos : 0 < Module.finrank (IntermediateField.adjoin L (Set.range y)) E := by
    rw [field_eq]
    exact hpos
  have transfer := GeomPointedRelations.graph_specialize x u
    (source S x hx i (unit f i hfi) X sub unitX u rel) P j den y v
    (generic_relations f φ i j hfj P hp a he) eq
  have dim := GeomImageTrdeg.trdeg_eq_two_of_finrank_pos L y hE pos
  have bound := GeomRankAssembly.finrank_bound_local L x y u v
    (generates f j₀ hf₀ gen i hfi) gen' transfer pos dim htr
    (localVal E y j yu hj hy ft noeth dim)
  rw [field_eq] at bound
  exact bound

end Q476.GeomCurveRank
