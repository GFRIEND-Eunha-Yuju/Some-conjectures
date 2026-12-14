import Mathlib
import Q476.GeomGraded

/-!
# Homogeneous pullback of an equation on a product of projective spaces

Each block is substituted by forms of a common degree. The degrees can
differ from block to block. The result is an equality of evaluations before
any projective rescaling.
-/

namespace Q476.GeomChartPullback

open MvPolynomial

variable {K σ I J : Type*} [Field K] {D : I → Type*}
  [Fintype I] [∀ i, Fintype (D i)] [Fintype J]

/-- Degree of a product of powers after grouping the variables by block. -/
theorem degree_sum (w : I → ℕ) (v : ℕ) (e : (Sigma D ⊕ J) →₀ ℕ)
    {d : I → ℕ} {m : ℕ}
    (h : (∀ i, (∑ a, e (Sum.inl ⟨i, a⟩)) = d i) ∧ (∑ j, e (Sum.inr j)) = m) :
    (∑ k ∈ e.support, (Sum.elim (fun a : Sigma D => w a.1) (fun _ : J => v) k) * e k) =
      (∑ i, w i * d i) + v * m := by
  change e.sum (fun k n => Sum.elim (fun a : Sigma D => w a.1) (fun _ : J => v) k * n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => mul_zero _), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, h.1, h.2]

theorem blocks_substitute
    (F : ∀ i, D i → MvPolynomial σ K) (G : J → MvPolynomial σ K)
    {w : I → ℕ} {v : ℕ}
    (hF : ∀ i a, (F i a).IsHomogeneous (w i)) (hG : ∀ j, (G j).IsHomogeneous v)
    (p : MvPolynomial (Sigma D ⊕ J) K) {d : I → ℕ} {m : ℕ}
    (hp : GeomGraded.HasDegrees p d m) :
    ∃ Q : MvPolynomial σ K, Q.IsHomogeneous ((∑ i, w i * d i) + v * m) ∧
      ∀ u : σ → K, eval u Q = eval (GeomLocal.coordinates (D := D)
        (fun i a => eval u (F i a)) (fun j => eval u (G j))) p := by
  let substVar : Sigma D ⊕ J → MvPolynomial σ K :=
    Sum.elim (fun a => F a.1 a.2) G
  let weight : Sigma D ⊕ J → ℕ := Sum.elim (fun a => w a.1) (fun _ => v)
  have hweight (k) : (substVar k).IsHomogeneous (weight k) := by
    rcases k with ⟨i, a⟩ | j
    · exact hF i a
    · exact hG j
  refine ⟨eval₂ C substVar p, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro e he
    apply IsHomogeneous.C_mul
    rw [← degree_sum w v e (hp e he)]
    exact IsHomogeneous.prod e.support (fun k => substVar k ^ e k)
      (fun k => weight k * e k) (fun k _ => (hweight k).pow _)
  · intro u
    have comp : (eval u).comp (C : K →+* MvPolynomial σ K) = RingHom.id K :=
      RingHom.ext fun r => eval_C r
    have values : (fun k => eval u (substVar k)) = GeomLocal.coordinates (D := D)
        (fun i a => eval u (F i a)) (fun j => eval u (G j)) := by
      funext k
      cases k <;> rfl
    rw [eval_eval₂, comp, eval₂_id, values]

/-- On the triple graph the outer coordinates are the two positive blocks. -/
theorem triple_substitute
    (F₀ F₁ F₂ : J → MvPolynomial σ K) {d₀ d₁ d₂ : ℕ}
    (h₀ : ∀ j, (F₀ j).IsHomogeneous d₀)
    (h₁ : ∀ j, (F₁ j).IsHomogeneous d₁)
    (h₂ : ∀ j, (F₂ j).IsHomogeneous d₂)
    (p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K)
    {d : Fin 2 → ℕ} {m : ℕ} (hp : GeomGraded.HasDegrees p d m) :
    ∃ Q : MvPolynomial σ K, Q.IsHomogeneous (d₀ * d 0 + d₁ * m + d₂ * d 1) ∧
      ∀ u : σ → K, eval u Q = eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J)
        ![(fun j => eval u (F₀ j)), (fun j => eval u (F₂ j))]
        (fun j => eval u (F₁ j))) p := by
  have hF : ∀ (i : Fin 2) (j : J), (![F₀, F₂] i j).IsHomogeneous (![d₀, d₂] i) := by
    intro i j
    fin_cases i
    · exact h₀ j
    · exact h₂ j
  obtain ⟨Q, hQ, heval⟩ := blocks_substitute (D := fun _ : Fin 2 => J)
    ![F₀, F₂] F₁ (w := ![d₀, d₂]) hF h₁ p hp
  refine ⟨Q, ?_, ?_⟩
  · simpa [Fin.sum_univ_two, add_right_comm] using hQ
  · intro u
    have hblocks : (fun (i : Fin 2) j => eval u (![F₀, F₂] i j)) =
        ![(fun j => eval u (F₀ j)), (fun j => eval u (F₂ j))] := by
      funext i j
      fin_cases i <;> rfl
    rw [heval u, hblocks]

end Q476.GeomChartPullback
