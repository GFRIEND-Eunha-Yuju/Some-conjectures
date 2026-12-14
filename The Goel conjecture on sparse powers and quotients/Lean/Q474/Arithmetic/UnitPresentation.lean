import Q474.Arithmetic.LaurentRows
import Q474.Decision.LaurentSupport

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι]
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "A" => AddMonoidAlgebra K (ι → ℤ)

def UnitPresentation (g : ι → K) (w : ℕ) (x : A) (z : (ι → ℤ) × K × K) : Prop :=
  z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧ x = AddMonoidAlgebra.single z.1 z.2.1 ∧
    (∏ j, g j ^ z.1 j) = z.2.2 ^ w

theorem unitPresentation_exists (g : ι → K) (w : ℕ) (x : A)
    (χ : Λ →* Kˣ) (hχ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j)
    (hlift : ∀ b, ∃ u : Kˣ, χ b = u ^ w) (hx : IsUnit x) :
    ∃ z, UnitPresentation g w x z := by
  let e := AddMonoidAlgebra.toMultiplicative K (ι → ℤ)
  obtain ⟨b,c,hc,hb⟩ := laurent_unit_single (hx.map e)
  obtain ⟨u,hu⟩ := hlift b
  refine ⟨(b.toAdd,c,u),hc,u.ne_zero,?_,?_⟩
  · apply e.injective
    rw [hb]
    simp [e]
  · change (∏ j, g j ^ b.toAdd j) = (u : K) ^ w
    rw [← hχ b,hu,Units.val_pow_eq_pow_val]

theorem effective_unitPresentation :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (g : ι → K) (w : ℕ) (x : AddMonoidAlgebra K (ι → ℤ)),
      ALL (χ : Multiplicative (ι → ℤ) →* Kˣ)
        (_ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j)
        (_ : ∀ b, ∃ u : Kˣ, χ b = u ^ w) (_ : IsUnit x),
      FIND z : (ι → ℤ) × K × K, UnitPresentation g w x z) := by
  eff_intro' ι K g w x χ hχ hlift hx
  eff_search
  · exact unitPresentation_exists g w x χ hχ hlift hx
  · eff
  · eff_intro z
    eff_apply can_semi_of_decide
    unfold UnitPresentation
    eff

end
end Q474.Arithmetic
