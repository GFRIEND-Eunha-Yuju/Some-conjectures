import Mathlib

open scoped NumberField

namespace Bridge434

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
  [Algebra K E] (L : IntermediateField K E)

/-- The bottom prime is recovered by contraction in the definition of
the ramification index. -/
theorem ramification_tower (p : Ideal (𝓞 L)) (w : Ideal (𝓞 E)) [w.LiesOver p] :
    w.ramificationIdx (𝓞 K) = p.ramificationIdx (𝓞 K) * w.ramificationIdx (𝓞 L) := by
  apply Ideal.ramificationIdx_tower

theorem unramified_tower_iff (v : Ideal (𝓞 K)) (p : Ideal (𝓞 L)) (w : Ideal (𝓞 E))
    [v.IsPrime] [p.IsPrime] [w.IsPrime] [p.LiesOver v] [w.LiesOver p] (_hw : w ≠ ⊥) :
    w.ramificationIdx (𝓞 K) = 1 ↔
      p.ramificationIdx (𝓞 K) = 1 ∧ w.ramificationIdx (𝓞 L) = 1 := by
  rw [ramification_tower L p w]
  constructor
  · intro h
    exact ⟨Nat.dvd_one.mp ⟨_, h.symm⟩, Nat.dvd_one.mp ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩⟩
  · rintro ⟨hp, hw⟩
    rw [hp, hw, one_mul]

end Bridge434
