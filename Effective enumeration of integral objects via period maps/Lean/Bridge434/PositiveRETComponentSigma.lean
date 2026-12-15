import Mathlib

namespace Positive

theorem ret_sigma_homeo {I D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (a : I → D → E) (hc : ∀ i, Continuous (a i)) (ho : ∀ i, IsOpenMap (a i))
    (hi : ∀ i, Function.Injective (a i)) (hd : ∀ i j x y, a i x = a j y → i = j)
    (hs : ∀ y, ∃ i x, a i x = y) :
    ∃ e : (Σ _ : I, D) ≃ₜ E, ∀ i x, e ⟨i,x⟩ = a i x := by
  have h : Function.Bijective (fun z : (Σ _ : I, D) => a z.1 z.2) := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      change a i x = a j y at hxy
      obtain rfl := hd i j x y hxy
      obtain rfl := hi i hxy
      rfl
    · intro y
      obtain ⟨i, x, hx⟩ := hs y
      exact ⟨⟨i, x⟩, hx⟩
  refine ⟨(Equiv.ofBijective _ h).toHomeomorphOfContinuousOpen ?_ ?_, fun _ _ => rfl⟩
  · exact continuous_sigma_iff.mpr fun i => hc i
  · exact isOpenMap_sigma.mpr fun i => ho i

end Positive
