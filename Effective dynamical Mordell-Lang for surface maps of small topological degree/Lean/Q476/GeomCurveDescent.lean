import Mathlib
import Q476.GeomDescent

/-!
# Descent of a finite family of curve certificates

For a pair of projective points we allow different coordinate index types.
All members of the family descend to one number field. The member used to
bound the height may vary from point to point.
-/

namespace Q476.GeomCurveDescent

open GeomDescent GeomPlaces

variable {E L D J T : Type*} [Field E] [Field L]

/-- Evaluate a polynomial vector on the two coordinate blocks. -/
noncomputable def vector (p : J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) E)
    (x : D → E) (y : J → E) (j : J) : E :=
  MvPolynomial.eval
    (GeomLocal.coordinates (D := fun _ : Fin 1 => D) (fun _ => x) y) (p j)

theorem map_vector (φ : E →+* L)
    {r : J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) E}
    {p : J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) L}
    (hmap : ∀ j, MvPolynomial.map φ (r j) = p j)
    (x : D → E) (y : J → E) (j : J) :
    φ (vector r x y j) = vector p (φ ∘ x) (φ ∘ y) j := by
  have coords :
      φ ∘ GeomLocal.coordinates (D := fun _ : Fin 1 => D) (fun _ => x) y =
        GeomLocal.coordinates (D := fun _ : Fin 1 => D) (fun _ => φ ∘ x) (φ ∘ y) := by
    funext a
    cases a <;> rfl
  unfold vector
  rw [MvPolynomial.map_eval, hmap j, coords]

variable [Fintype D] [Fintype J] [Fintype T]

/-- A common height bound for a finite family defined over a number field. -/
theorem uniform_pair [NumberField E]
    (r : T → J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) E)
    {m c : ℕ} (hm : 0 < m) (e : ℕ)
    (hr : ∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => D) (r t j) m ![c]) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ (t : T) (x : D → E) (y : J → E),
      x ≠ 0 → y ≠ 0 → vector (r t) x y ≠ 0 →
      (∀ i j, vector (r t) x y i * y j ^ (m * (e + 1)) =
        vector (r t) x y j * y i ^ (m * (e + 1))) →
      (e : ℝ) * normalizedHeight y ≤ c * normalizedHeight x + Real.log A / m := by
  obtain ⟨A, hA, bound⟩ := GeomCertificate.uniform_height_comparison
    (D := fun _ : Fin 1 => D) r hm e ![c] hr
  refine ⟨A, hA, ?_⟩
  intro t x y hx hy hn hc
  simpa [Fin.sum_univ_one] using
    bound t (fun _ => x) y (vector (r t) x y) (fun _ => hx) hy hn (fun _ => rfl) hc

/-- Descend the entire family together. The cross equations and nonzero
test are imposed on the original vector over the algebraic extension L.
Taking (c,e) equal to (B,1) or (2,3) gives the two curve comparisons. -/
theorem exists_descended_bound (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [Algebra.IsIntegral K L]
    (p : T → J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) L)
    {m c : ℕ} (hm : 0 < m) (e : ℕ)
    (hp : ∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => D) (p t j) m ![c]) :
    ∃ (M : IntermediateField K L) (hM : NumberField M),
      letI := hM
      ∃ (r : T → J → MvPolynomial (Sigma (fun _ : Fin 1 => D) ⊕ J) M) (A : ℕ),
        1 ≤ (A : ℝ) ∧ (∀ t j, MvPolynomial.map (algebraMap M L) (r t j) = p t j) ∧
        (∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => D) (r t j) m ![c]) ∧
        ∀ (t : T) (x : D → M) (y : J → M),
          let X := algebraMap M L ∘ x
          let Y := algebraMap M L ∘ y
          x ≠ 0 → y ≠ 0 → vector (p t) X Y ≠ 0 →
          (∀ i j, vector (p t) X Y i * Y j ^ (m * (e + 1)) =
            vector (p t) X Y j * Y i ^ (m * (e + 1))) →
          (e : ℝ) * normalizedHeight y ≤ c * normalizedHeight x + Real.log A / m := by
  obtain ⟨M, hM, q, hq, _⟩ := common_number_field K (fun a : T × J => p a.1 a.2)
  let _ := hM
  let r := fun t j => q (t, j)
  have hmap (t : T) (j : J) :
      MvPolynomial.map (algebraMap M L) (r t j) = p t j := hq (t, j)
  have hr : ∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => D) (r t j) m ![c] :=
    fun t j => degrees_of_map (algebraMap M L) (hmap t j) (hp t j)
  obtain ⟨A, hA, bound⟩ := uniform_pair r (c := c) hm e hr
  refine ⟨M, hM, r, A, hA, hmap, hr, ?_⟩
  intro t x y
  dsimp only
  intro hx hy hn hc
  obtain ⟨hne, hcross⟩ := descend_at (algebraMap M L) y (vector (r t) x y) _
    (m * (e + 1)) (map_vector _ (hmap t) x y) hn hc
  exact bound t x y hx hy hne hcross

end Q476.GeomCurveDescent
