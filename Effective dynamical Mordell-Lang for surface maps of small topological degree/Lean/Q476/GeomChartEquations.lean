import Mathlib
import Q476.GeomChartPullback
import Q476.GeomChartScale

/-! The zero test on a triple graph is a single homogeneous equation on
the source chart. Its degree and coefficients are fixed independently of
the point and the choice of representatives. -/

namespace Q476.GeomChartEquations

open MvPolynomial

variable {K σ J : Type*} [Field K] [Fintype J]
    (F₀ F₁ F₂ : J → MvPolynomial σ K) {d₀ d₁ d₂ : ℕ}
    (h₀ : ∀ j, (F₀ j).IsHomogeneous d₀)
    (h₁ : ∀ j, (F₁ j).IsHomogeneous d₁)
    (h₂ : ∀ j, (F₂ j).IsHomogeneous d₂)
    (p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K)
    {d : Fin 2 → ℕ} {m : ℕ} (hp : GeomGraded.HasDegrees p d m)

include h₀ h₁ h₂ hp

theorem triple_zero_iff :
    ∃ Q : MvPolynomial σ K, Q.IsHomogeneous (d₀ * d 0 + d₁ * m + d₂ * d 1) ∧
      ∀ (u : σ → K) (s₀ s₁ s₂ : K), s₀ ≠ 0 → s₁ ≠ 0 → s₂ ≠ 0 →
        (eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J)
          ![s₀ • (fun j => eval u (F₀ j)), s₂ • (fun j => eval u (F₂ j))]
          (s₁ • (fun j => eval u (F₁ j)))) p = 0 ↔ eval u Q = 0) := by
  obtain ⟨Q, hQ, heval⟩ :=
    GeomChartPullback.triple_substitute F₀ F₁ F₂ h₀ h₁ h₂ p hp
  refine ⟨Q, hQ, ?_⟩
  intro u s₀ s₁ s₂ hs₀ hs₁ hs₂
  have hs : ∀ i : Fin 2, ![s₀, s₂] i ≠ 0 := by
    intro i
    fin_cases i
    · exact hs₀
    · exact hs₂
  have hblocks : (fun i : Fin 2 => ![s₀, s₂] i •
      ![(fun j => eval u (F₀ j)), (fun j => eval u (F₂ j))] i) =
      ![s₀ • (fun j => eval u (F₀ j)), s₂ • (fun j => eval u (F₂ j))] := by
    funext i
    fin_cases i <;> rfl
  rw [heval u, ← hblocks]
  exact GeomChartScale.eval_scale_eq_zero_iff (D := fun _ : Fin 2 => J)
    p hp ![(fun j => eval u (F₀ j)), (fun j => eval u (F₂ j))]
    (fun j => eval u (F₁ j)) ![s₀, s₂] s₁ hs hs₁

theorem triple_representatives_iff :
    ∃ Q : MvPolynomial σ K, Q.IsHomogeneous (d₀ * d 0 + d₁ * m + d₂ * d 1) ∧
      ∀ (u : σ → K) (x y z : J → K),
        (∃ s : K, s ≠ 0 ∧ x = s • (fun j => eval u (F₀ j))) →
        (∃ s : K, s ≠ 0 ∧ y = s • (fun j => eval u (F₁ j))) →
        (∃ s : K, s ≠ 0 ∧ z = s • (fun j => eval u (F₂ j))) →
        (eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J) ![x, z] y) p = 0 ↔
          eval u Q = 0) := by
  obtain ⟨Q, hQ, h⟩ := triple_zero_iff F₀ F₁ F₂ h₀ h₁ h₂ p hp
  refine ⟨Q, hQ, ?_⟩
  rintro u x y z ⟨s₀, hs₀, rfl⟩ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  exact h u s₀ s₁ s₂ hs₀ hs₁ hs₂

end Q476.GeomChartEquations
