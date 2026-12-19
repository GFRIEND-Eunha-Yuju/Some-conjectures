import Mathlib

namespace Q478.External

theorem algHom_card_of_span {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field Ω] [Algebra R Ω] {n : ℕ} (e : Fin n → A)
    (he : Submodule.span R (Set.range e) = ⊤) :
    Finite (A →ₐ[R] Ω) ∧ Nat.card (A →ₐ[R] Ω) ≤ n := by
  let ev : (A →ₗ[R] Ω) →ₗ[Ω] (Fin n → Ω) :=
    { toFun := fun f i => f (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective ev := by
    intro f g h
    apply LinearMap.ext_on he
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  have h := (linearIndependent_algHom_toLinearMap R A Ω).map' ev
    (LinearMap.ker_eq_bot.mpr hi)
  letI := h.finite
  letI := Fintype.ofFinite (A →ₐ[R] Ω)
  exact ⟨inferInstance, by simpa only [Nat.card_eq_fintype_card, Module.finrank_pi,
    Fintype.card_fin] using h.fintype_card_le_finrank⟩

#print axioms algHom_card_of_span
end Q478.External
