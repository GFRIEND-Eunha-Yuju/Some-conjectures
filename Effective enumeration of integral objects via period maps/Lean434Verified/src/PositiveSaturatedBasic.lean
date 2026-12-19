import PositiveNode

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

private theorem basic_eval {R : Type} [CommRing R]
    (x : Spec (CommRingCat.of qbar) ⟶ Spec (CommRingCat.of R)) (t : R) :
    (x default : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen t ↔
      (Spec.preimage x).hom t ≠ 0 := by
  have he : (x default : PrimeSpectrum R) =
      PrimeSpectrum.comap (Spec.preimage x).hom (⊥ : PrimeSpectrum qbar) := by
    change x default = Spec.map (Spec.preimage x) (⊥ : PrimeSpectrum qbar)
    rw [Spec.map_preimage]
    exact congrArg x (Subsingleton.elim _ _)
  rw [he, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal,
    Ideal.mem_comap, PrimeSpectrum.asIdeal_bot] <;> rfl

theorem basic_at_point {R : Type} [CommRing R] (O : Set (Spec (CommRingCat.of R)))
    (ho : IsOpen O) (x : Spec (CommRingCat.of qbar) ⟶ Spec (CommRingCat.of R))
    (hx : x default ∈ O) :
    ∃ t : R, (Spec.preimage x).hom t ≠ 0 ∧
      ∀ y : Spec (CommRingCat.of qbar) ⟶ Spec (CommRingCat.of R),
        (Spec.preimage y).hom t ≠ 0 → y default ∈ O := by
  change Set (PrimeSpectrum R) at O
  change IsOpen O at ho
  change (x default : PrimeSpectrum R) ∈ O at hx
  obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ht, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx ho
  exact ⟨t, (basic_eval x t).mp ht, fun y hy => hs ((basic_eval y t).mpr hy)⟩

#print axioms basic_at_point
end Positive
