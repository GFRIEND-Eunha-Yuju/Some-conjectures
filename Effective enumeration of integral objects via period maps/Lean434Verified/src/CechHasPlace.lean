import CechPlace

open AlgebraicGeometry CategoryTheory NumberField

namespace Bridge434.Cech
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency.types false

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases h : P = ⊥
  · subst P
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hx x
    change z * x * x + z - 1 = 0 at hz
    have hu : IsUnit (x * x + 1) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨z, ?_⟩
      linear_combination hz
    by_contra hn
    have hpos : 0 < x * x := mul_self_pos.mpr hn
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
  · have : P.IsMaximal := hp.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem has_place {K : Type u} [Field K] [NumberField K] {B : Scheme.{u}}
    [Nonempty B] (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j] :
    Nonempty (Place j) := by
  have : IsJacobsonRing ℤ := int_jacobson
  have : IsJacobsonRing (𝓞 K) := isJacobsonRing_of_isIntegral (R := ℤ)
  have ho : IsOpen (Set.range (basePrime j)) := IsOpenImmersion.isOpen_range j
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := nonempty_inter_closedPoints
    (Set.range_nonempty (basePrime j)) ho.isLocallyClosed
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (basePrime j v)).mp hv
  exact ⟨⟨v, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩⟩

#print axioms has_place
end Bridge434.Cech
