import Q473.CountBridge.AffineDimension
import Q473.CountBridge.FiniteAtlas
import Q473.CountBridge.OpenDimension

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u

/-- A finite affine cover and the dimensions of its coordinate rings give one
finite dimension bound for the whole scheme, including the empty case. -/
theorem exists_scheme_dimension_bound {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType x] [QuasiCompact x] :
    ∃ d : ℕ, topologicalKrullDim X ≤ d := by
  classical
  obtain ⟨ι, hι, R, f, ho, hc, ha⟩ := exists_finite_affine_charts x
  let : Fintype ι := Fintype.ofFinite ι
  have hb (i : ι) : ∃ d : ℕ, topologicalKrullDim (Spec (R i)) ≤ d := by
    obtain ⟨alg, hfin⟩ := ha i
    exact exists_affine_dimension_bound k (R i)
  choose d hd using hb
  refine ⟨Finset.univ.sup d, dim_le_of_open_charts ?_⟩
  intro z
  obtain ⟨i, hi⟩ := hc z
  have := ho i
  refine ⟨Spec (R i), inferInstance, f i, (f i).isOpenEmbedding, hi, ?_⟩
  exact (hd i).trans (Nat.cast_le.mpr (Finset.le_sup (f := d) (Finset.mem_univ i)))

end Q473.CountBridge
