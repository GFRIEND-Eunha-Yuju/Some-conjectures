import Mathlib

/-! Compact sets of representatives of projective points over a local field.
Each representative has a coordinate equal to one. We do not require a
continuous choice of such a coordinate. -/

namespace Q473.Height

def normalizedReps (K D : Type*) [NormedField K] : Set (D → K) :=
  {x | (∀ i, ‖x i‖ ≤ 1) ∧ ∃ j, x j = 1}

variable {K D E : Type*} [NormedField K]

theorem normalized_rep_ne_zero {x : D → K} (hx : x ∈ normalizedReps K D) : x ≠ 0 := by
  obtain ⟨j, hj⟩ := hx.2
  intro h
  exact zero_ne_one ((congrFun h j).symm.trans hj)

/-- The closed unit polydisc intersected with the finite union of the
closed hyperplanes on which one coordinate equals one. -/
theorem isCompact_normalizedReps [Finite D] [ProperSpace K] :
    IsCompact (normalizedReps K D) := by
  have hball : IsCompact (Set.univ.pi (fun _ : D => Metric.closedBall (0 : K) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hplanes : IsClosed (⋃ j : D, {x : D → K | x j = 1}) :=
    isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_apply j) continuous_const
  have he : normalizedReps K D =
      Set.univ.pi (fun _ : D => Metric.closedBall (0 : K) 1) ∩
        (⋃ j : D, {x : D → K | x j = 1}) := by
    ext x
    simp [normalizedReps, Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact hball.inter_right hplanes

/-- Divide by a coordinate of largest norm. The index type may be empty,
since a nonzero vector already gives an index. -/
theorem exists_normalized_rep [Fintype D] (x : D → K) (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ c • x ∈ normalizedReps K D := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset D)
    (fun t => ‖x t‖) ⟨i, Finset.mem_univ i⟩
  have hp : 0 < ‖x j‖ := (norm_pos_iff.mpr hi).trans_le (hj i (Finset.mem_univ i))
  have hn : x j ≠ 0 := norm_pos_iff.mp hp
  refine ⟨(x j)⁻¹, inv_ne_zero hn, fun t => ?_, j, ?_⟩
  · change ‖(x j)⁻¹ * x t‖ ≤ 1
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact hj t (Finset.mem_univ t))
  · exact inv_mul_cancel₀ hn

def normalizedLocus (F : E → (D → K) → K) : Set (D → K) :=
  {x | x ∈ normalizedReps K D ∧ ∀ e, F e x = 0}

/-- Any family of continuous equations cuts out a closed subset of the
compact set of normalized representatives. -/
theorem isCompact_normalizedLocus [Finite D] [ProperSpace K]
    (F : E → (D → K) → K) (hF : ∀ e, Continuous (F e)) :
    IsCompact (normalizedLocus F) := by
  have he : normalizedLocus F = normalizedReps K D ∩
      (⋂ e, {x : D → K | F e x = 0}) := by
    ext x
    simp [normalizedLocus]
  rw [he]
  exact isCompact_normalizedReps.inter_right
    (isClosed_iInter fun e => isClosed_eq (hF e) continuous_const)

theorem exists_normalized_locus_rep [Fintype D] (F : E → (D → K) → K)
    (hom : ∀ e (c : K) (x : D → K), F e x = 0 → F e (c • x) = 0)
    (x : D → K) (hx : x ≠ 0) (h : ∀ e, F e x = 0) :
    ∃ c : K, c ≠ 0 ∧ c • x ∈ normalizedLocus F := by
  obtain ⟨c, hc, hrep⟩ := exists_normalized_rep x hx
  exact ⟨c, hc, hrep, fun e => hom e c x (h e)⟩

theorem isCompact_normalized_polynomial_locus [Finite D] [ProperSpace K]
    (F : E → MvPolynomial D K) :
    IsCompact (normalizedLocus (fun e x => MvPolynomial.eval x (F e))) :=
  isCompact_normalizedLocus _ (fun e => MvPolynomial.continuous_eval (F e))

/-- The equations may have different degrees. -/
theorem exists_normalized_polynomial_rep [Fintype D] (F : E → MvPolynomial D K)
    (hom : ∀ e, ∃ d, (F e).IsHomogeneous d)
    (x : D → K) (hx : x ≠ 0) (h : ∀ e, MvPolynomial.eval x (F e) = 0) :
    ∃ c : K, c ≠ 0 ∧
      c • x ∈ normalizedLocus (fun e y => MvPolynomial.eval y (F e)) := by
  refine exists_normalized_locus_rep (fun e y => MvPolynomial.eval y (F e)) ?_ x hx h
  intro e c y hy
  obtain ⟨d, hd⟩ := hom e
  rw [hd.eval_smul c y, hy, mul_zero]

end Q473.Height
