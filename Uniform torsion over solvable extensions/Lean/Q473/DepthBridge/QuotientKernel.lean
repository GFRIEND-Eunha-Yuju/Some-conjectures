import Q473.DepthBridge.StablePoints
import Q473.DepthBridge.PairLayers

namespace Q473.DepthBridge

open Q473.Variety Q473.ModelBridge Q473.Main Q473.PrimeBridge Q473.Limit

/-- The geometric subgroup specified by residue coordinates is finite and
annihilated by the modulus, including at level zero. -/
theorem stablePointGroup_finite {p : ℕ} [Fact p.Prime] {I N X : Type}
    [Fintype I] [Fintype N] [AddCommGroup X] (C : LayerCoordinates p N X)
    (k : ℕ) (W : AddSubgroup (I × N → ZMod (p ^ k))) :
    (stablePointGroup C k W : Set (I → X)).Finite ∧
      ∀ x ∈ stablePointGroup C k W, (p ^ k) • x = 0 := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(Set.toFinite (W : Set (I × N → ZMod (p ^ k)))).image (powerPoint C k), ?_⟩
  rintro _ ⟨v, _, rfl⟩
  exact powerPoint_killed C k v

/-- On the first summand of the product, the geometric quotient has the
prescribed lattice as the inverse image of its kernel. -/
theorem pair_kernel {p : ℕ} [Fact p.Prime] {I N X Y Z : Type} [Fintype I] [Fintype N]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (E : Z ≃+ ((I → X) × Y)) (C : LayerCoordinates p N X)
    (D : LayerCoordinates p (I × N) Y) (k : ℕ)
    (S : Set ↥(padicLattice p (I × N))) (W : AddSubgroup (I × N → ZMod (p ^ k)))
    (hS : ∀ x, padicReduction p (I × N) k x ∈ W ↔ x ∈ S)
    (q : AddMonoid.End Z) (hq : ∀ z, q z = 0 ↔ (E z).1 ∈ stablePointGroup C k W)
    (u : I × N → ℤ_[p]) :
    q (pairLayers E C D k (levelMap p (I × N) k u, 0)) = 0 ↔
      padicLatticeEquiv p (I × N) u ∈ S := by
  rw [hq, pairLayers_apply]
  change powerPoint C k (padicReduction p (I × N) k (padicLatticeEquiv p (I × N) u)) ∈
    stablePointGroup C k W ↔ padicLatticeEquiv p (I × N) u ∈ S
  refine Iff.trans ?_ (hS (padicLatticeEquiv p (I × N) u))
  constructor
  · rintro ⟨v, hv, he⟩
    exact (powerPoint_injective (I := I) C k he) ▸ hv
  · intro hv
    exact ⟨_, hv, rfl⟩

end Q473.DepthBridge
