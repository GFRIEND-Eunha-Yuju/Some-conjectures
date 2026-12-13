import Mathlib

namespace ELV
open scoped RealInnerProductSpace
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := WithLp 2 (Plane × ℝ)

noncomputable def pyramid {n : ℕ} (x : Fin 5 → EuclideanSpace ℝ (Fin 2)) (y : Fin n → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Option (Fin 5 ⊕ Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)
  | none => WithLp.toLp 2 (0, a)
  | some (.inl i) => WithLp.toLp 2 (x i, 0)
  | some (.inr i) => WithLp.toLp 2 (y i, b)

private theorem exposed {s : Set Space} {p : Space} (hp : p ∈ s)
    (v : Plane) (w : ℝ)
    (h : ∀ z ∈ s, z = p ∨
      ⟪v,z.ofLp.1⟫ + w*z.ofLp.2 < ⟪v,p.ofLp.1⟫ + w*p.ofLp.2) :
    p ∈ (convexHull ℝ s).extremePoints ℝ := by
  let f := fun z : Space => ⟪v,z.ofLp.1⟫ + w*z.ofLp.2
  let t := {z | z = p ∨ f z < f p}
  have combine : ∀ u ∈ t, ∀ r ∈ t, ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
      (u = p ∧ r = p) ∨ f (α • u + β • r) < f p := by
    intro u hu r hr α β hα hβ he
    have heq : f (α • u + β • r) = α*f u + β*f r := by
      simp [f, inner_add_right, real_inner_smul_right]
      <;> ring
    rw [heq]
    change u = p ∨ f u < f p at hu
    change r = p ∨ f r < f p at hr
    rcases hu with hu|hu <;> rcases hr with hr|hr
    · exact Or.inl ⟨hu,hr⟩
    · subst u; right; linarith [mul_lt_mul_of_pos_left hr hβ, congrArg (fun c => c * f p) he]
    · subst r; right; linarith [mul_lt_mul_of_pos_left hu hα, congrArg (fun c => c * f p) he]
    · right; linarith [mul_lt_mul_of_pos_left hu hα, mul_lt_mul_of_pos_left hr hβ, congrArg (fun c => c * f p) he]
  have ct : Convex ℝ t := by
    rw [convex_iff_openSegment_subset]
    intro u hu r hr z hz
    obtain ⟨α,β,hα,hβ,he,rfl⟩ := hz
    rcases combine u hu r hr α β hα hβ he with ⟨rfl,rfl⟩|hlt
    · left; rw [← add_smul,he,one_smul]
    · exact Or.inr hlt
  have incl : convexHull ℝ s ⊆ t := convexHull_min (fun z hz => h z hz) ct
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hp, ?_⟩
  intro u hu r hr hz
  obtain ⟨α,β,hα,hβ,he,hz⟩ := hz
  rcases combine u (incl hu) r (incl hr) α β hα hβ he with hh|hlt
  · exact hh.1
  · rw [hz] at hlt; exact (lt_irrefl _ hlt).elim

private theorem strict_dot {u v : Plane} (he : ‖u‖ = ‖v‖) (hne : v ≠ u) :
    ⟪u,v⟫ < ⟪u,u⟫ := by
  have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  rw [norm_sub_sq_real,he] at h
  rw [real_inner_self_eq_norm_sq, he]; linarith

theorem pyramid_hull {n : ℕ} (x : Fin 5 → Plane) (y : Fin n → Plane) (a b : ℝ)
    (ha : 0 < a) (hb : b < 0) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1 / 100)
    (hspan : affineSpan ℝ (Set.range x) = ⊤) :
    affineSpan ℝ (Set.range (pyramid x y a b)) = ⊤ ∧
    (convexHull ℝ (Set.range (pyramid x y a b))).extremePoints ℝ = Set.range (pyramid x y a b) := by
  constructor
  · let s := affineSpan ℝ (Set.range (pyramid x y a b))
    let t : AffineSubspace ℝ Plane := {
      carrier := {u | WithLp.toLp 2 (u, (0 : ℝ)) ∈ s}
      smul_vsub_vadd_mem' := by
        intro c u v r hu hv hr
        change WithLp.toLp 2 (_, (0 : ℝ)) ∈ s
        convert s.smul_vsub_vadd_mem c (show WithLp.toLp 2 (u, (0 : ℝ)) ∈ s from hu)
          (show WithLp.toLp 2 (v, (0 : ℝ)) ∈ s from hv)
          (show WithLp.toLp 2 (r, (0 : ℝ)) ∈ s from hr) using 1
        apply WithLp.ofLp_injective
        simp [vsub_eq_sub,vadd_eq_add] }
    have ht : affineSpan ℝ (Set.range x) ≤ t := by
      apply affineSpan_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_affineSpan ℝ (show WithLp.toLp 2 (x i, (0 : ℝ)) ∈ Set.range (pyramid x y a b) from ⟨some (.inl i),rfl⟩)
    rw [hspan] at ht
    have he (u : Plane) : WithLp.toLp 2 (u,(0 : ℝ)) ∈ s := ht (by trivial : u ∈ (⊤ : AffineSubspace ℝ Plane))
    have hap : WithLp.toLp 2 ((0 : Plane),a) ∈ s := mem_affineSpan ℝ ⟨none,rfl⟩
    apply top_unique
    intro z _
    change z ∈ s
    convert s.smul_vsub_vadd_mem (z.ofLp.2 / a) hap (he 0) (he z.ofLp.1) using 1
    apply WithLp.ofLp_injective
    ext <;> simp [vsub_eq_sub,vadd_eq_add,div_mul_cancel₀ _ ha.ne']
  · refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i,rfl⟩
    rcases i with _|⟨i|i⟩
    · apply exposed (Set.mem_range_self _) 0 1
      rintro _ ⟨_|⟨j|j⟩,rfl⟩ <;> simp [pyramid,ha,hb.trans ha]
    · apply exposed (Set.mem_range_self _) (x i) 0
      rintro _ ⟨_|⟨j|j⟩,rfl⟩
      · right; simp [pyramid,real_inner_self_eq_norm_sq,hx]
      · by_cases he : x j = x i
        · left; simp [pyramid,he]
        · right; simpa [pyramid] using strict_dot ((hx i).trans (hx j).symm) he
      · right; have h := sq_nonneg ‖x i - y j‖
        rw [norm_sub_sq_real,hx,hy] at h; simp [pyramid,real_inner_self_eq_norm_sq,hx]; linarith
    · apply exposed (Set.mem_range_self _) (y i) (1/b)
      have heq : 1/b*b = 1 := div_mul_cancel₀ _ hb.ne
      rintro _ ⟨_|⟨j|j⟩,rfl⟩
      · right; have hneg := mul_neg_of_neg_of_pos (show 1/b < 0 by exact div_neg_of_pos_of_neg one_pos hb) ha
        simp only [pyramid,WithLp.ofLp_toLp,inner_zero_right,real_inner_self_eq_norm_sq,hy]; linarith
      · right; have h := sq_nonneg ‖y i - x j‖
        rw [norm_sub_sq_real,hy,hx] at h; simp only [pyramid,WithLp.ofLp_toLp,real_inner_self_eq_norm_sq,hy]; linarith
      · by_cases he : y j = y i
        · left; simp [pyramid,he]
        · right; simpa [pyramid] using strict_dot ((hy i).trans (hy j).symm) he
end ELV

