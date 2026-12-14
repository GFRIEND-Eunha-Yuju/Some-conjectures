import Q474.Arithmetic.Independence
import Q474.Arithmetic.Restriction
import Q474.Arithmetic.Content

/-! Adjoining roots outside the chosen group cannot create an identity. -/
namespace Q474.Arithmetic
open MonoidAlgebra
variable {K Γ : Type*} [Field K] [CharZero K] [CommGroup Γ]

theorem quotient_tail_descent
    (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    (F G : MonoidAlgebra (Polynomial K) Γ)
    (H : MonoidAlgebra (Polynomial K) Kˣ) (M : ℕ)
    (h : ∀ m ≥ M, recurrenceEval ((Units.coeHom K).comp χ) m F =
      recurrenceEval ((Units.coeHom K).comp χ) m G * recurrenceEval (Units.coeHom K) m H) :
    G ∣ F := by
  apply (embedded_dvd_iff χ hχ G F).mp
  refine ⟨H, ?_⟩
  apply recurrence_eq_of_tail (Units.coeHom K) (fun _ _ e => Units.ext e) _ _ M
  intro m hm
  rw [map_mul, eval_embedding, eval_embedding]
  exact h m hm

theorem content_quotient_tail_iff
    (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    (F G D : MonoidAlgebra (Polynomial K) Γ) (c : Polynomial K) (hc : c ≠ 0)
    (hG : G = single (1 : Γ) c * D) (M : ℕ) :
    (∃ H : MonoidAlgebra (Polynomial K) Kˣ, ∀ m : ℕ, M ≤ m →
      c.eval (m : K) * recurrenceEval ((Units.coeHom K).comp χ) m F =
        recurrenceEval ((Units.coeHom K).comp χ) m G * recurrenceEval (Units.coeHom K) m H)
      ↔ D ∣ F := by
  constructor
  · rintro ⟨H, h⟩
    have hd : G ∣ single (1 : Γ) c * F := by
      apply quotient_tail_descent χ hχ _ _ H M
      intro m hm
      rw [map_mul]
      have he : recurrenceEval ((Units.coeHom K).comp χ) m (single (1 : Γ) c) =
          c.eval (m : K) := by
        unfold recurrenceEval
        rw [orbitEval_single, map_one, one_pow, mul_one]
        rfl
      rw [he]
      exact h m hm
    obtain ⟨J, hJ⟩ := hd
    refine ⟨J, ?_⟩
    rw [hG, mul_assoc] at hJ
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro γ
    have hg := congrArg (fun P : MonoidAlgebra (Polynomial K) Γ => P.coeff γ) hJ
    simp only [coeff_single_one_mul] at hg
    exact mul_left_cancel₀ hc hg
  · rintro ⟨J, hJ⟩
    refine ⟨mapDomainRingHom (Polynomial K) χ J, ?_⟩
    intro m _
    rw [eval_embedding]
    exact recurrence_multiplier _ m c F G J (hadamard_content_identity hG hJ)

end Q474.Arithmetic
