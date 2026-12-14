import Q474.TorusDescent
import Q474.Counter.OrbitIntegral

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Arith AddMonoidAlgebra

namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local instance groundNumberIntegral : NumberField (ground K) := NumberField.of_module_finite K _

theorem torus_local (g : α → K) (hg : ∀ i, g i ≠ 0)
    (r : AddMonoidAlgebra K (Option α → ℤ)) :
    ∀ᶠ v : FinPlace (ground K) in cofinite, ∀ m : ℕ, 0 < m →
      v.valuation (ground K) (m : ground K) = 1 →
      v.valuation (ground K) (((torusOrbit g hg m).map (algebraMap K (ground K))).toRingHom r) ≤ 1 := by
  have hc : ∀ᶠ v : FinPlace (ground K) in cofinite, ∀ u ∈ r.coeff.support,
      v.valuation (ground K) (algebraMap K (ground K) (r.coeff u)) ≤ 1 := by
    apply (eventually_all_finset _).mpr
    intro u _
    filter_upwards [Place.eventually_iff_fin.mp
      (Place.eventually_le_one (algebraMap K (ground K) (r.coeff u)))] with v hv
    exact (v.abv_le_one_iff _).mp hv
  have hu : ∀ᶠ v : FinPlace (ground K) in cofinite, ∀ i,
      v.valuation (ground K) (algebraMap K (ground K) (g i)) = 1 :=
    eventually_all.mpr fun i => eventually_cofinite.mpr (Counter.finite_nonunits
      ((map_ne_zero_iff _ (algebraMap K (ground K)).injective).mpr (hg i)))
  filter_upwards [hc,hu] with v hv hvu m hm hunit
  have he (i : Option α) :
      v.valuation (ground K) (algebraMap K (ground K) (orbitTuple g hg m i : K)) = 1 := by
    cases i with
    | none => simpa [orbitTuple, hm] using hunit
    | some i =>
      change v.valuation (ground K) (algebraMap K (ground K) (g i ^ m)) = 1
      rw [map_pow, map_pow, hvu, one_pow]
  rw [torusOrbit, Sp.pt_map, Sp.toRingHom_pt, RingHom.comp_apply, ← sum_coeff_single r]
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  apply (v.valuation (ground K)).map_sum_le
  intro u h
  rw [torusEvaluation_single, map_mul, map_mul, map_prod, map_prod]
  simpa only [map_zpow₀, he, one_zpow, Finset.prod_const_one, mul_one] using hv u h

theorem torus_exception_bound (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (Z : Set (Sp (AddMonoidAlgebra K (Option α → ℤ)))) (hZ : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ b : ℕ, ∀ m, (torusOrbit g hg m).support ∈ Z → m ≤ b :=
  torus_descent g hg hind (torus_local g hg) Z hZ hn

end Q474.Geometry
