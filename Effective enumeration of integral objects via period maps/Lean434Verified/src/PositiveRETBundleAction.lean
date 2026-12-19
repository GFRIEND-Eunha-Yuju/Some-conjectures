import Mathlib

namespace Positive

variable {I X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (Z : FiberBundleCore I X G)

def retDeck (g : G) (z : Z.TotalSpace) : Z.TotalSpace :=
  ⟨z.1, (show G from z.2) * g⁻¹⟩

theorem ret_deck_laws :
    (∀ x, retDeck Z 1 x = x) ∧
    (∀ g k x, retDeck Z (g * k) x = retDeck Z g (retDeck Z k x)) ∧
    (∀ g x, Z.proj (retDeck Z g x) = Z.proj x) ∧
    (∀ x g, retDeck Z g x = x → g = 1) ∧
    (∀ x y, Z.proj x = Z.proj y → ∃ g, retDeck Z g x = y) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨x, t⟩
    change G at t
    simp [retDeck]
  · rintro g k ⟨x, t⟩
    change G at t
    simp [retDeck, mul_assoc]
  · intro x g h
    have e : (show G from x.2) * g⁻¹ = (show G from x.2) :=
      congrArg (fun z : Z.TotalSpace => (show G from z.2)) h
    exact inv_eq_one.mp (mul_left_cancel (e.trans (mul_one _).symm))
  · rintro ⟨x, t⟩ ⟨y, s⟩ h
    change x = y at h
    subst y
    change G at t s
    refine ⟨s⁻¹ * t, ?_⟩
    simp [retDeck, ← mul_assoc]

end Positive
