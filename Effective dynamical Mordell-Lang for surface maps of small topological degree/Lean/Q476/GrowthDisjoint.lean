import Mathlib

/-! Labelling the complex embeddings by separated approximations. -/

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- Each separated centre determines a distinct embedding. The number of
centres then forces the list to exhaust all embeddings. -/
theorem exists_embedding_equiv (θ : K) (z : Fin r → ℂ) (hr : r = Module.finrank ℚ K)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → 4 * ε < ‖z i - z j‖)
    (hnear : ∀ i, ∃ e : K →+* ℂ, ‖z i - e θ‖ < ε) :
    ∃ E : Fin r ≃ (K →+* ℂ), ∀ i, ‖z i - E i θ‖ < ε := by
  choose e he using hnear
  have inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have hi := he i
    rw [hij] at hi
    have tri := dist_triangle (z i) (e j θ) (z j)
    rw [dist_comm (e j θ) (z j)] at tri
    simp only [dist_eq_norm] at tri
    linarith only [tri, hi, he j, hε, hsep i j hne]
  have card : Fintype.card (Fin r) = Fintype.card (K →+* ℂ) := by
    rw [Fintype.card_fin, NumberField.Embeddings.card K ℂ, hr]
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨inj, card⟩), he⟩

/-- Refinement inside the doubled disc retains the label of its centre. -/
theorem refine_embedding_error (θ : K) (z : Fin r → ℂ) (E : Fin r ≃ (K →+* ℂ))
    {ε δ : ℝ} (hsep : ∀ i j, i ≠ j → 4 * ε < ‖z i - z j‖)
    (hnear : ∀ i, ‖z i - E i θ‖ < ε) {i : Fin r} {w : ℂ}
    (hw : ‖w - z i‖ < 2 * ε) (hδ : δ ≤ ε)
    (hroot : ∃ e : K →+* ℂ, ‖w - e θ‖ < δ) :
    ‖w - E i θ‖ < δ := by
  obtain ⟨e, he⟩ := hroot
  obtain ⟨j, rfl⟩ := E.surjective e
  have same : i = j := by
    by_contra hne
    have first := dist_triangle (z i) w (z j)
    have second := dist_triangle w (E j θ) (z j)
    rw [dist_comm (z i) w] at first
    rw [dist_comm (E j θ) (z j)] at second
    simp only [dist_eq_norm] at first second
    linarith only [first, second, hw, he, hδ, hnear j, hsep i j hne]
  rw [same]
  exact he

end Q476.Growth
