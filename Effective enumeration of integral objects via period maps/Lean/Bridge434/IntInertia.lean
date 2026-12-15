import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1000

theorem can_int_inertia :
    Can (ALL (R : Type) [CommRing R] [ERep R],
      getE (fun x y : R => x - y) ⟶ₑ finData R ⟶ₑ
      INPUT σ : R → R, ALL w : Ideal R,
      getE (fun x : R => x ∈ w) ⟶ₑ getE (∀ z : R, σ z - z ∈ w)) := by
  eff_intro R _ _ hsub hfin σ w hmem
  eff_have hp : getE (fun z : R => σ z - z ∈ w)
  · eff_intro z
    eff
  eff

#print axioms can_int_inertia

end Q478.External
