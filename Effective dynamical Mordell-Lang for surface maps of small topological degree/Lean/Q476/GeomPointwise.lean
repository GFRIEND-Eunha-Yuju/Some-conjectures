import Mathlib
import Q476.GeomCertificate

/-! The particular weight vectors used on the two graphs in Sections 3–4
and on the graph of a map of degree at least two in Section 7. -/

namespace Q476.GeomPointwise

open GeomPlaces NumberField

variable {K J : Type*} [Field K] [NumberField K] [Fintype J]

/-- A witness at one point. A different member of the same family may
witness a different point, with the same degree and coefficient bound. -/
def Witness {n : ℕ} (x : Fin n → J → K) (y : J → K) (c : Fin n → ℕ)
    (m e : ℕ) (A : ℝ) : Prop :=
  ∃ (p : J → MvPolynomial (Sigma (fun _ : Fin n => J) ⊕ J) K) (F : J → K),
    F ≠ 0 ∧
    (∀ j, F j = MvPolynomial.eval (GeomLocal.coordinates (D := fun _ => J) x y) (p j)) ∧
    (∀ j, GeomLocal.HasDegrees (D := fun _ => J) (p j) m c) ∧
    (∀ j, ∀ d ∈ (p j).support, IsIntegral ℤ ((p j).coeff d)) ∧
    (∀ (v : InfinitePlace K) j, (∑ d ∈ (p j).support, v ((p j).coeff d)) ≤ A) ∧
    (∀ i j, F i * y j ^ (m * (e + 1)) = F j * y i ^ (m * (e + 1)))

theorem compare {n m e : ℕ} {A : ℝ} {x : Fin n → J → K} {y : J → K}
    {c : Fin n → ℕ} (hm : 0 < m) (hA : 1 ≤ A)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (w : Witness x y c m e A) :
    (e : ℝ) * normalizedHeight y ≤
      (∑ i, (c i : ℝ) * normalizedHeight (x i)) + Real.log A / m := by
  obtain ⟨p, F, hF, heval, hd, hint, hcoeff, hcross⟩ := w
  exact GeomCertificate.height_comparison (D := fun _ => J) x y F p hm c hA
    hx hy hF heval hd hint hcoeff hcross

theorem triple {p q r : J → K} {b m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (w : Witness ![p,r] q ![b,1] m (4*b+2) A) :
    (4 * (b : ℝ) + 2) * normalizedHeight q ≤
      b * normalizedHeight p + normalizedHeight r + Real.log A / m := by
  have hx : ∀ i : Fin 2, ![p,r] i ≠ 0 := by
    intro i
    fin_cases i
    · exact hp
    · exact hr
  simpa [Fin.sum_univ_two] using compare hm hA hx hq w

theorem pair {p q : J → K} {B m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0)
    (w : Witness ![p] q ![B] m 1 A) :
    normalizedHeight q ≤ B * normalizedHeight p + Real.log A / m := by
  have hx : ∀ i : Fin 1, ![p] i ≠ 0 := by
    intro i
    fin_cases i
    exact hp
  simpa [Fin.sum_univ_one] using compare hm hA hx hq w

theorem curve {p q : J → K} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0)
    (w : Witness ![q] p ![2] m 3 A) :
    (3 / 2 : ℝ) * normalizedHeight p - (Real.log A / m) / 2 ≤ normalizedHeight q := by
  have hx : ∀ i : Fin 1, ![q] i ≠ 0 := by
    intro i
    fin_cases i
    exact hq
  have h := compare hm hA hx hp w
  simp [Fin.sum_univ_one] at h
  linarith only [h]

end Q476.GeomPointwise
