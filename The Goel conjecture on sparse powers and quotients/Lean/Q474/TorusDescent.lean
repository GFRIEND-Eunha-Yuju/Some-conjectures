import Q474.StratumBound
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.FiniteType
import Q474.Geometry.TorusOrbit

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Arith AddMonoidAlgebra

namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local instance groundNumberDescent : NumberField (ground K) := NumberField.of_module_finite K _

set_option maxHeartbeats 1800000 in
theorem torus_descent
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (hlocal : ∀ r : AddMonoidAlgebra K (Option α → ℤ),
      ∀ᶠ v : FinPlace (ground K) in cofinite, ∀ m : ℕ, 0 < m →
      v.valuation (ground K) (m : ground K) = 1 →
      v.valuation (ground K) (((torusOrbit g hg m).map (algebraMap K (ground K))).toRingHom r) ≤ 1)
    (Z : Set (Sp (AddMonoidAlgebra K (Option α → ℤ)))) (hZ : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ b : ℕ, ∀ m, (torusOrbit g hg m).support ∈ Z → m ≤ b := by
  have : IsNoetherianRing (AddMonoidAlgebra K (Option α → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing K _
  let test := fun (v : FinPlace (ground K))
      (z : (Sp (AddMonoidAlgebra K (Option α → ℤ))).pt (ground K)) =>
    ∃ m : ℕ, 0 < m ∧ v.valuation (ground K) (m : ground K) = 1 ∧
      z = (torusOrbit g hg m).map (algebraMap K (ground K))
  have ht (r : AddMonoidAlgebra K (Option α → ℤ)) :
      ∀ᶠ v in cofinite, ∀ z, test v z → v.valuation (ground K) (z.toRingHom r) ≤ 1 := by
    filter_upwards [hlocal r] with v hv z hz
    obtain ⟨m,hm,hv',rfl⟩ := hz
    exact hv m hm hv'
  refine orbit_bound_by_descent (torusOrbit g hg) Z hZ ?_
  intro W _ i _ hi
  have := (IsClosedImmersion.isAffine_surjective_of_isAffine i).1
  have : NoetherianSpace W := i.isEmbedding.isInducing.noetherianSpace
  have hp : Set.range i ≠ Set.univ := fun he => hn (Set.eq_univ_of_univ_subset (he ▸ hi))
  let ρ := i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))
  have hl := closed_stratum_test i test (fun v a => v.valuation (ground K) a ≤ 1) ht
  obtain ⟨F,B,hF,hf,h⟩ := stratum_bound ρ (stratumUnits i) (stratumUnits_regular i)
    g hg hind (fun v z => test v (i.pt z)) hl (stratum_relation i hp)
  refine ⟨F,hF,hf,B,?_⟩
  intro m z he hz
  by_cases hm : 0 < m
  · obtain ⟨hbase,htime,hval⟩ := stratum_orbit_values i g hg m hm z he
    refine h m hm z hbase hz ?_ htime hval
    intro v hv
    exact ⟨m,hm,hv,by rw [Scheme.pt.pt_map,he]⟩
  · omega

end Q474.Geometry
