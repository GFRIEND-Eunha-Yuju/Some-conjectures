import Mathlib

open Module

namespace Q473.Height

variable {I R F M N : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Field F] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module F N]

/-- The determinant relative to a fixed generic basis changes by the
image of the determinant over the overlap ring. The map to the generic
fibre is only assumed to be additive and compatible with scalars. -/
theorem frame_transition_det (φ : R →+* F) (μ : M →+ N)
    (hμ : ∀ r m, μ (r • m) = φ r • μ m)
    (β : Basis I F N) (a b : Basis I R M) :
    β.det (fun i => μ (a i)) = β.det (fun i => μ (b i)) * φ (b.det a) := by
  have hm : β.toMatrix (fun i => μ (a i)) =
      β.toMatrix (fun i => μ (b i)) * (b.toMatrix a).map φ := by
    ext i j
    rw [Matrix.mul_apply]
    change β.coord i (μ (a j)) = ∑ t, β.coord i (μ (b t)) * φ (b.repr (a j) t)
    conv_lhs => rw [← b.sum_repr (a j)]
    simp only [map_sum, hμ, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [β.det_apply, β.det_apply, hm, Matrix.det_mul, b.det_apply, φ.map_det,
    RingHom.mapMatrix_apply]

/-- A change of local frame is a unit before mapping to the function
field. Only the denominator must be known to be nonzero. -/
theorem frame_transition_isUnit (φ : R →+* F) (μ : M →+ N)
    (hμ : ∀ r m, μ (r • m) = φ r • μ m)
    (β : Basis I F N) (a b : Basis I R M)
    (hb : β.det (fun i => μ (b i)) ≠ 0) :
    ∃ u : R, IsUnit u ∧ φ u =
      β.det (fun i => μ (a i)) / β.det (fun i => μ (b i)) := by
  refine ⟨b.det a, b.isUnit_det a, ?_⟩
  rw [frame_transition_det φ μ hμ β a b, mul_comm, mul_div_cancel_right₀ _ hb]

/-- The two membership statements needed for the canonical transition
functions in a line bundle atlas. -/
theorem frame_transition_mem {k : Type*} [Field k] [Algebra k F]
    (S : Subalgebra k F) [Module S M] (μ : M →+ N)
    (hμ : ∀ (r : S) (m : M), μ (r • m) = (r : F) • μ m)
    (β : Basis I F N) (a b : Basis I S M) {Ja Jb : F}
    (ha : Ja = β.det (fun i => μ (a i))) (hb : Jb = β.det (fun i => μ (b i)))
    (hna : Ja ≠ 0) (hnb : Jb ≠ 0) :
    Ja / Jb ∈ S ∧ Jb / Ja ∈ S := by
  subst Ja
  subst Jb
  obtain ⟨u, _, hu⟩ := frame_transition_isUnit S.val.toRingHom μ hμ β a b hnb
  obtain ⟨v, _, hv⟩ := frame_transition_isUnit S.val.toRingHom μ hμ β b a hna
  rw [← hu, ← hv]
  exact ⟨u.property, v.property⟩

end Q473.Height
