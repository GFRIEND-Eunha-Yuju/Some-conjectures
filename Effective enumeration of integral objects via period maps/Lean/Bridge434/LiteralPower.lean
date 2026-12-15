import OAI.NumberTheory.EffectiveVojta.InterpretingHeights

open AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace Q478.External

variable {X : Scheme.{0}} {H : X.Line} {m d r : ℕ} {s : Fin m → X.Raw}

theorem literal_power_generates (h : H.Generates s) (e : Fin r ≃ (Fin d → Fin m)) :
    (H ^ d).Generates (fun j => ∏ a : Fin d, s (e j a)) := by
  constructor
  · intro j
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (LineBundle.reg_prod (I := Finset.univ) (N := fun _ : Fin d => H)
        (f := fun a => s (e j a)) (fun a _ => h.reg (e j a)))
  · intro x
    obtain ⟨i, hi⟩ := h.exists_isUnit x
    refine ⟨e.symm (fun _ => i), ?_⟩
    rw [e.apply_symm_apply, Finset.prod_const, Pi.pow_apply]
    exact hi.pow _

theorem literal_power_scale (e : Fin r ≃ (Fin d → Fin m))
    {F : Type} [Field F] (y : X.pt F) (u : Fin m → F)
    (hu : ∃ c : F, c ≠ 0 ∧ ∀ i, u i = c * y.eval (s i)) :
    ∃ c : F, c ≠ 0 ∧ ∀ j, (∏ a : Fin d, u (e j a)) =
      c * y.eval (∏ a : Fin d, s (e j a)) := by
  obtain ⟨c, hc, he⟩ := hu
  refine ⟨c ^ d, pow_ne_zero _ hc, fun j => ?_⟩
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_prod]

end Q478.External
