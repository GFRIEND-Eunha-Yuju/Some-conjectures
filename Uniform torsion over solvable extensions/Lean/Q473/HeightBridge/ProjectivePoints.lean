import Mathlib

/-! Coordinates of projective points, normalized on a fixed standard open. -/

namespace Q473.Height

variable {k D P : Type*} [Field k]

private noncomputable def chartScale (i₀ : D) (p : Projectivization k (D → k)) : k := by
  classical
  exact if p.rep i₀ = 0 then 1 else (p.rep i₀)⁻¹

private theorem chartScale_ne_zero (i₀ : D) (p : Projectivization k (D → k)) :
    chartScale i₀ p ≠ 0 := by
  unfold chartScale
  split
  · exact one_ne_zero
  · next h => exact inv_ne_zero h

/-- Preserve the chosen representative off the designated standard open. -/
noncomputable def projectiveCoords (i₀ : D) (p : Projectivization k (D → k)) : D → k :=
  chartScale i₀ p • p.rep

theorem projectiveCoords_ne_zero (i₀ : D) (p : Projectivization k (D → k)) :
    projectiveCoords i₀ p ≠ 0 :=
  smul_ne_zero (chartScale_ne_zero i₀ p) p.rep_ne_zero

theorem mk_projectiveCoords (i₀ : D) (p : Projectivization k (D → k)) :
    Projectivization.mk k (projectiveCoords i₀ p) (projectiveCoords_ne_zero i₀ p) = p := by
  exact ((Projectivization.mk_eq_mk_iff' k _ _ (projectiveCoords_ne_zero i₀ p)
    p.rep_ne_zero).mpr ⟨chartScale i₀ p, rfl⟩).trans p.mk_rep

theorem projectiveCoords_injective (ι : P → Projectivization k (D → k))
    (hι : Function.Injective ι) (i₀ : D) :
    ∀ p q (c : k), c ≠ 0 →
      (∀ j, projectiveCoords i₀ (ι p) j = c * projectiveCoords i₀ (ι q) j) → p = q := by
  intro p q c _ heq
  apply hι
  have h : c • projectiveCoords i₀ (ι q) = projectiveCoords i₀ (ι p) :=
    funext fun j => (heq j).symm
  exact (mk_projectiveCoords i₀ (ι p)).symm.trans
    (((Projectivization.mk_eq_mk_iff' k _ _ (projectiveCoords_ne_zero i₀ (ι p))
      (projectiveCoords_ne_zero i₀ (ι q))).mpr ⟨c, h⟩).trans (mk_projectiveCoords i₀ (ι q)))

theorem projectiveCoords_normalized (i₀ : D) (p : Projectivization k (D → k))
    (h : p.rep i₀ ≠ 0) : projectiveCoords i₀ p i₀ = 1 := by
  change chartScale i₀ p * p.rep i₀ = 1
  unfold chartScale
  rw [ite_eq_right h, inv_mul_cancel₀ h]

theorem projectiveCoords_ratio (i₀ : D) (p : Projectivization k (D → k)) (j l : D) :
    projectiveCoords i₀ p j / projectiveCoords i₀ p l = p.rep j / p.rep l :=
  mul_div_mul_left _ _ (chartScale_ne_zero i₀ p)

/-- Ratios are independent of the lift used as input. -/
theorem projectiveCoords_ratio_of_mk (i₀ : D) (p : Projectivization k (D → k))
    (y : D → k) (hy : y ≠ 0) (h : Projectivization.mk k y hy = p) (j l : D) :
    projectiveCoords i₀ p j / projectiveCoords i₀ p l = y j / y l := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _
    (projectiveCoords_ne_zero i₀ p) hy).mp ((mk_projectiveCoords i₀ p).trans h.symm)
  have hne : c ≠ 0 := by
    intro hz
    exact projectiveCoords_ne_zero i₀ p (hc.symm.trans (by rw [hz, zero_smul]))
  rw [← hc]
  exact mul_div_mul_left _ _ hne

theorem projectiveCoords_of_chart (i₀ : D) (p : Projectivization k (D → k))
    (y : D → k) (hy : y i₀ = 1)
    (hq : ∃ h : y ≠ 0, Projectivization.mk k y h = p) : projectiveCoords i₀ p = y := by
  obtain ⟨h, hm⟩ := hq
  have hn : p.rep i₀ ≠ 0 := by
    intro hz
    have he := projectiveCoords_ratio_of_mk i₀ p y h hm i₀ i₀
    rw [projectiveCoords_ratio, hz, hy, div_zero, div_one] at he
    exact zero_ne_one he
  funext j
  have he := projectiveCoords_ratio_of_mk i₀ p y h hm j i₀
  rw [projectiveCoords_normalized i₀ p hn, hy, div_one, div_one] at he
  exact he

/-- One chart identification supplies normalization and the evaluation identities. -/
theorem projectiveCoords_chart_eval (ι : P → Projectivization k (D → k)) (i₀ : D)
    (U : P → Prop) (y : ∀ p, U p → D → k)
    (hy : ∀ p hp, y p hp i₀ = 1)
    (hchart : ∀ p hp, ∃ h : y p hp ≠ 0, Projectivization.mk k (y p hp) h = ι p) :
    (∀ p, U p → projectiveCoords i₀ (ι p) i₀ = 1) ∧
    (∀ p hp j, y p hp j = projectiveCoords i₀ (ι p) j / projectiveCoords i₀ (ι p) i₀) := by
  have he (p : P) (hp : U p) :=
    projectiveCoords_of_chart i₀ (ι p) (y p hp) (hy p hp) (hchart p hp)
  constructor
  · intro p hp
    rw [he p hp, hy p hp]
  · intro p hp j
    rw [he p hp, hy p hp, div_one]

end Q473.Height
