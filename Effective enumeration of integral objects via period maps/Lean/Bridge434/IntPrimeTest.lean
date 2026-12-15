import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1000

def intPrimeTest {R : Type} [CommRing R] (P : R → Prop) : Prop :=
  P 0 ∧ ¬ P 1 ∧ (∀ x y, P x → P y → P (x + y)) ∧
    (∀ x y, P y → P (x * y)) ∧ (∀ x y, P (x * y) → P x ∨ P y)

theorem intPrimeTest_iff {R : Type} [CommRing R] (P : R → Prop) :
    intPrimeTest P ↔ ∃ I : Ideal R, I.IsPrime ∧ ∀ x, P x ↔ x ∈ I := by
  constructor
  · rintro ⟨hz, ho, ha, hm, hp⟩
    let I : Ideal R := {
      carrier := {x | P x}
      zero_mem' := hz
      add_mem' := fun {x y} => ha x y
      smul_mem' := fun x y => hm x y }
    refine ⟨I, ⟨?_, fun {x y} => hp x y⟩, fun _ => Iff.rfl⟩
    intro he
    apply ho
    change (1 : R) ∈ I
    rw [he]
    trivial
  · rintro ⟨I, hi, h⟩
    unfold intPrimeTest
    simp only [h]
    exact ⟨I.zero_mem, fun h1 => hi.ne_top (top_unique (by
      intro x _
      simpa using I.mul_mem_left x h1)),
      fun _ _ => I.add_mem, fun x _ => I.mul_mem_left x, fun _ _ => hi.mem_or_mem⟩

theorem can_intPrimeTest :
    Can (ALL (R : Type) [CommRing R] [ERep R],
      getE (0 : R) ⟶ₑ getE (1 : R) ⟶ₑ getE (fun x y : R => x + y) ⟶ₑ
      getE (fun x y : R => x * y) ⟶ₑ finData R ⟶ₑ
      INPUT P : R → Prop, getE (intPrimeTest P)) := by
  eff_intro R _ _ hz ho ha hm hf P
  unfold intPrimeTest
  eff

#print axioms intPrimeTest_iff
#print axioms can_intPrimeTest

end Q478.External

