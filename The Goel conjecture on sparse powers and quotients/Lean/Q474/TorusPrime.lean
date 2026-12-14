import Q474.TorusIsolation
import Q474.Counter.GroundPlaces
import Q474.Geometry.TorusGraph

open AlgebraicGeometry CategoryTheory Filter AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith

namespace Q474.Geometry
open scoped NumberField Classical
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local instance groundNumberPrimes : NumberField (ground K) := NumberField.of_module_finite K _
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

set_option maxHeartbeats 2400000 in
theorem torus_prime (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (i : Fin n) (hi : 1 < ((p i).coeff.support.image (fun w => w ∘ some)).card)
    (S : Finset (FinPlace K)) :
    ∃ B : ℕ, ∀ m : ℕ, B < m →
      let z := fun j => torusEvaluation (orbitTuple g hg m) (p j)
      ∃ v : FinPlace K, v ∉ S ∧ v.valuation K (m : K) = 1 ∧
        (Counter.placeOrder v K).ord (z i) = 1 ∧
        ∀ j, j ≠ i → (Counter.placeOrder v K).ord (z j) = 0 := by
  have hlocal (a : AddMonoidAlgebra K (Option α → ℤ)) :
      ∀ᶠ v in cofinite, ∀ z, orbitTest (𝟙 T) g hg v z →
        v.valuation (ground K) (z.toRingHom a) ≤ 1 := by
    filter_upwards [torus_local g hg a] with v hv z hz
    obtain ⟨m,hm,hu,rfl⟩ := hz
    rw [Scheme.pt.pt_id]
    exact hv m hm hu
  obtain ⟨B,hB⟩ := torus_graph_isolation g hg hind p (fun j => (hp j).ne_zero) i hi
    (S.image (Counter.groundPlaceEquiv K)) (torus_graph_bound p hp hd _ hlocal)
  refine ⟨B,fun m hm => ?_⟩
  obtain ⟨v,hv,hu,h1,h0⟩ := hB m hm
  obtain ⟨w,rfl⟩ := (Counter.groundPlaceEquiv K).surjective v
  have hor (x : K) :
      (Counter.placeOrder (Counter.groundPlaceEquiv K w) (ground K)).ord
        (algebraMap K (ground K) x) = (Counter.placeOrder w K).ord x :=
    congrArg (fun t => -WithZero.log t) (Counter.ground_valuation w x)
  refine ⟨w,fun hw => hv (Finset.mem_image_of_mem _ hw),?_,?_,fun j hj => ?_⟩
  · rwa [← Counter.ground_valuation, map_natCast]
  · rwa [← hor]
  · rw [← hor]
    exact h0 j hj

end Q474.Geometry
