import Q474.Arithmetic.TorusEmbed
import Q474.Counter.GroundPlaces

open AlgebraicGeometry Filter OAI.NumberTheory.Transcendence.Arith Q474.Geometry
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local instance groundNumberOrder : NumberField (ground K) := NumberField.of_module_finite K _
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ
local notation "L" => AddMonoidAlgebra K (Option α → ℤ)

theorem torus_integral_base (g : α → K) (hg : ∀ i, g i ≠ 0) (p : L) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 →
      v.valuation K (torusEvaluation (orbitTuple g hg m) p) ≤ 1 := by
  have hc : Tendsto (Counter.groundPlaceEquiv K) cofinite cofinite :=
    (Counter.groundPlaceEquiv K).injective.tendsto_cofinite
  filter_upwards [hc.eventually (torus_local g hg p)] with v hv m hm hu
  have h := hv m hm (by rw [← map_natCast (algebraMap K (ground K)), Counter.ground_valuation]; exact hu)
  rw [torusOrbit, Sp.pt_map, Sp.toRingHom_pt, RingHom.comp_apply, Counter.ground_valuation] at h
  exact h

theorem torus_unit_order (g : α → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j)
    (p : R) (hp : IsUnit (torusEmbed p)) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 →
      (Counter.placeOrder v K).ord (recurrenceEval χ m p) = 0 := by
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp hp
  filter_upwards [torus_integral_base g hg (torusEmbed p), torus_integral_base g hg q]
    with v h1 h2 m hm hu
  have he : v.valuation K (torusEvaluation (orbitTuple g hg m) (torusEmbed p)) = 1 := by
    apply le_antisymm (h1 m hm hu)
    have h := mul_le_of_le_one_right
      (show 0 ≤ v.valuation K (torusEvaluation (orbitTuple g hg m) (torusEmbed p)) from zero_le)
      (h2 m hm hu)
    rwa [← map_mul, ← map_mul, hq, map_one, map_one] at h
  change -WithZero.log (v.valuation K (recurrenceEval χ m p)) = 0
  rw [← torusEmbed_eval g hg χ hχ m hm, he]
  simp

end Q474.Arithmetic
