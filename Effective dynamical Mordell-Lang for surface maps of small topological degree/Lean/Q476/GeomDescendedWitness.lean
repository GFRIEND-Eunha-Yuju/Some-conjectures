import Mathlib
import Q476.GeomCoefficientDescent
import Q476.GeomFiniteWitness

/-!
# Q476. A uniform arithmetic witness from geometric certificates

The coefficient projection is chosen from a finite family. The uniform
bound for that family is fixed before the point and the projection are known.
-/

namespace Q476.GeomDescendedWitness

variable {K L J T : Type*} [Field K] [NumberField K] [Field L] [Fintype J] [Finite T]
    {n : ℕ}

theorem uniform_witness (φ : K →+* L)
    (p : T → J → MvPolynomial (Sigma (fun _ : Fin n => J) ⊕ J) L)
    (m e : ℕ) (c : Fin n → ℕ)
    (hd : ∀ t j, GeomLocal.HasDegrees (D := fun _ => J) (p t j) m c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (x : Fin n → J → K) (y : J → K),
      (∃ t : T,
        (fun j => MvPolynomial.eval (φ ∘ GeomLocal.coordinates (D := fun _ => J) x y)
          (p t j)) ≠ 0 ∧
        ∀ i j, MvPolynomial.eval (φ ∘ GeomLocal.coordinates (D := fun _ => J) x y) (p t i) *
          φ (y j) ^ (m * (e + 1)) =
          MvPolynomial.eval (φ ∘ GeomLocal.coordinates (D := fun _ => J) x y) (p t j) *
          φ (y i) ^ (m * (e + 1))) →
      GeomPointwise.Witness x y c m e (A : ℝ) := by
  letI : Algebra K L := φ.toAlgebra
  obtain ⟨s, r, hs, hr⟩ := GeomCoefficientDescent.project_family K p
  have hdeg (u : Fin s) (j : J) :
      GeomLocal.HasDegrees (D := fun _ => J) (r u j) m c := by
    obtain ⟨t, ht⟩ := hs u
    exact fun d h => hd t j d (ht j h)
  obtain ⟨A, hA, hw⟩ := GeomFiniteWitness.uniform_witness r m e c hdeg
  refine ⟨A, hA, ?_⟩
  rintro x y ⟨t, hF, hcross⟩
  exact hw x y (hr t (GeomLocal.coordinates (D := fun _ => J) x y) y
    (m * (e + 1)) hF hcross)

end Q476.GeomDescendedWitness
