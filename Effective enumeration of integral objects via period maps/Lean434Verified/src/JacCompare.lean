import JacRelations
import JacComplete

namespace Bridge434.Jac

open KaehlerDifferential MvPolynomial

variable {A K : Type*} [CommRing A] [Field K] (φ : A →+* K)

theorem eval_rect_mul {r n σ : Type*} [Fintype σ]
    (B : Matrix r σ A) (D : Matrix σ n A) :
    (B * D).map φ = B.map φ * D.map φ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem eval_pairRows {σ : Type*} [DecidableEq σ] {n : ℕ}
    (t : σ → A) (I : Fin n → σ × σ) :
    (pairRows t I).map φ = pairRows (φ ∘ t) I := by
  ext i j
  simp only [Matrix.map_apply, pairRows, Matrix.of_apply, twistRow, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub, map_mul, Function.comp_apply]
  split_ifs <;> simp

variable {k : Type} [Field k] [Algebra k A] {r : Type*} [Fintype r]
    [DecidableEq r] {n : ℕ}

/-- Evaluate all rows over the same residue field. The input formula
for the values is supplied by rawVolume_local. -/
theorem compare_stalk_outputs (b : Module.Basis (Fin n) A Ω[A⁄k])
    (t : r ⊕ Fin n → A) (a : Fin n → r ⊕ Fin n)
    (hb : ∀ j, b j = KaehlerDifferential.D k A (t (a j)))
    (g : r → MvPolynomial (r ⊕ Fin n) k) (hg : ∀ i, aeval t (g i) = 0)
    (u : A) (hu : IsUnit u) {ι : Type*}
    (I : ι → Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)) (v : ι → A)
    (hv : ∀ j, v j = u * (pairRows t (I j) * diffCoords b t).det)
    (G : Matrix r (r ⊕ Fin n) K)
    (hG : G = (Matrix.of fun i j => aeval t (pderiv j (g i))).map φ)
    (hne : ∃ j, (stack G (pairRows (φ ∘ t) (I j))).det ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, (stack G (pairRows (φ ∘ t) (I j))).det = c * φ (v j) := by
  have hd := coordinate_frame_injective b t φ a hb
  have hz : G * (diffCoords b t).map φ = 0 := by
    rw [hG, ← eval_rect_mul, gradient_times_coordinates b t g hg]
    ext i j
    exact map_zero φ
  obtain ⟨j, hj⟩ := hne
  obtain ⟨c, hc, he⟩ := tangent_det_factor G _ hd hz ⟨_, hj⟩
  have hunit : φ u ≠ 0 := (hu.map φ).ne_zero
  refine ⟨c / φ u, div_ne_zero hc hunit, fun l => ?_⟩
  rw [he, hv, map_mul, φ.map_det]
  change _ = c / φ u * (φ u * ((pairRows t (I l) * diffCoords b t).map φ).det)
  rw [eval_rect_mul, eval_pairRows, ← mul_assoc, div_mul_cancel₀ _ hunit]

end Bridge434.Jac
