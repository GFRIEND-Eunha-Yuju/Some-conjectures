import Q474.Arithmetic.Orders
import Q474.Arithmetic.Hadamard
import Q474.Arithmetic.Evaluation

/-! The arithmetic dichotomy for a single progression.
The evaluation field can be an extension of the coefficient field.
Only the direction from integrality to nonnegative orders is needed. -/
namespace Q474.Arithmetic
open scoped BigOperators
variable {R E K Γ ι : Type*} [CommRing R] [Field E] [Field K] [CommGroup Γ] [Fintype ι]

/-- At a fixed point the orders are taken on the original numerator
and denominator prefactors, including the polynomial content. -/
def QuotientIsolated (outside : FiniteOrder E → Prop) (ev : R →+* E)
    (a b : R) (p : ι → R) : Prop :=
  ev a ≠ 0 ∧ ev b ≠ 0 ∧ (∀ j, ev (p j) ≠ 0) ∧
    ∀ i, ∃ v : FiniteOrder E, outside v ∧ v.ord (ev a) = 0 ∧ v.ord (ev b) = 0 ∧
      v.ord (ev (p i)) = 1 ∧ ∀ j, j ≠ i → v.ord (ev (p j)) = 0

theorem quotient_excess_obstruction
    {outside : FiniteOrder E → Prop} {ev : R →+* E} {a b : R} {p : ι → R}
    (f g : ι → ℕ) (h : QuotientIsolated outside ev a b p)
    (hex : ∃ i, f i < g i) :
    ∃ v : FiniteOrder E, outside v ∧
      v.ord (ev (a * ∏ j, p j ^ f j) / ev (b * ∏ j, p j ^ g j)) < 0 := by
  obtain ⟨i, hi⟩ := hex
  obtain ⟨ha, hb, hp, ho⟩ := h
  obtain ⟨v, hv, hva, hvb, hvp, hr⟩ := ho i
  refine ⟨v, hv, ?_⟩
  simp only [map_mul, map_prod, map_pow]
  exact v.quotient_negative ha hb hva hvb (fun j => ev (p j)) f g hp i hvp hr hi

/-- The same test both produces the content identity and excludes all large
integral quotients if the primitive denominator does not divide. -/
theorem quotient_progression
    (outside : FiniteOrder E → Prop) (ev : ℕ → R →+* E)
    (F G C a u : R) (p : ι → R) (f g : ι → ℕ) (hu : IsUnit u)
    (hF : F = a * ∏ j, p j ^ f j)
    (hG : G = C * (u * ∏ j, p j ^ g j))
    (M : ℕ) (his : ∀ m ≥ M, QuotientIsolated outside (ev m) a (C * u) p) :
    (∃ H : R, C * F = G * H) ∨
    (∀ m, (∀ v : FiniteOrder E, outside v → 0 ≤ v.ord (ev m F / ev m G)) → m < M) := by
  by_cases h : (u * ∏ j, p j ^ g j) ∣ (a * ∏ j, p j ^ f j)
  · obtain ⟨H, hH⟩ := h
    exact Or.inl ⟨H, hadamard_content_identity hG (hF.trans hH)⟩
  · right
    intro m hint
    apply lt_of_not_ge
    intro hm
    have he := hadamard_excess_of_not_dvd p f g a u hu h
    obtain ⟨v, hv, hn⟩ := quotient_excess_obstruction f g (his m hm) he
    have hs := hint v hv
    rw [hF, hG, ← mul_assoc C u] at hs
    exact (not_lt_of_ge hs) hn

/-- Evaluate the quotient in the coefficient field itself, while isolating
the factors over an extension. The resulting identity holds at all indices. -/
theorem recurrence_quotient_progression
    (χ : Γ →* K) (σ : K →+* E) (outside : FiniteOrder E → Prop)
    (integral : K → Prop)
    (hord : ∀ x : K, x ≠ 0 → integral x → ∀ v : FiniteOrder E, outside v → 0 ≤ v.ord (σ x))
    (F G a u : MonoidAlgebra (Polynomial K) Γ)
    (C : Polynomial K) (p : ι → MonoidAlgebra (Polynomial K) Γ)
    (f g : ι → ℕ) (hu : IsUnit u)
    (hF : F = a * ∏ j, p j ^ f j)
    (hG : G = MonoidAlgebra.single (1 : Γ) C * (u * ∏ j, p j ^ g j))
    (M : ℕ) (his : ∀ m ≥ M, QuotientIsolated outside (σ.comp (recurrenceEval χ m))
      a (MonoidAlgebra.single (1 : Γ) C * u) p) :
    (∃ H : MonoidAlgebra (Polynomial K) Γ, ∀ m : ℕ,
      C.eval (m : K) * recurrenceEval χ m F = recurrenceEval χ m G * recurrenceEval χ m H) ∨
    (∀ m, recurrenceEval χ m G ≠ 0 →
      integral (recurrenceEval χ m F / recurrenceEval χ m G) → m < M) := by
  rcases quotient_progression outside (fun m => σ.comp (recurrenceEval χ m))
      F G (MonoidAlgebra.single (1 : Γ) C) a u p f g hu hF hG M his with h | h
  · obtain ⟨H, hH⟩ := h
    exact Or.inl ⟨H, fun m => recurrence_multiplier χ m C F G H hH⟩
  · right
    intro m hGm hint
    apply lt_of_not_ge
    intro hm
    have hne : recurrenceEval χ m F ≠ 0 := by
      obtain ⟨ha, _, hp, _⟩ := his m hm
      have hn : (σ.comp (recurrenceEval χ m)) F ≠ 0 := by
        rw [hF, map_mul, map_prod]
        apply mul_ne_zero ha
        exact Finset.prod_ne_zero_iff.mpr fun j _ => by
          rw [map_pow]
          exact pow_ne_zero _ (hp j)
      intro hz
      apply hn
      rw [RingHom.comp_apply, hz, map_zero]
    apply (not_lt_of_ge hm)
    apply h m
    intro v hv
    have hv' := hord _ (div_ne_zero hne hGm) hint v hv
    rw [map_div₀] at hv'
    exact hv'

end Q474.Arithmetic
