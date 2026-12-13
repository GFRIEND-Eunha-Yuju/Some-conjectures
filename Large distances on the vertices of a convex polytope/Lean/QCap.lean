import QCapExtract

namespace ELV
open Set
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
private def e (i : Fin d) : V d := EuclideanSpace.single i (1:ℝ)
private def points (a : Fin d) (r ε : ℝ) := {x : V d | ‖x‖ = r ∧ dist x (r • e a) < ε / 2}

@[simp] private lemma ne (i : Fin d) : ‖e i‖ = 1 := by
  rw [e, ← EuclideanSpace.basisFun_apply]; exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
private lemma cap_pair {a i : Fin d} (ha : i ≠ a) {r ε t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) (min r (ε/4))) :
    ∃ y : ℝ, y < r ∧ y • e a + t • e i ∈ points a r ε ∧
      y • e a - t • e i ∈ points a r ε := by
  obtain ⟨ht0,htr⟩ := ht
  obtain ⟨htr,hte⟩ := lt_min_iff.mp htr
  have hr : 0 < r := ht0.trans htr
  let y := Real.sqrt (r^2 - t^2)
  have hy : y^2 = r^2 - t^2 := Real.sq_sqrt (by nlinarith)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyr : y < r := by nlinarith
  have hyl : r - t < y := by nlinarith
  have h : ∀ s : ℝ, |s| = t → y • e a + s • e i ∈ points a r ε := by
    intro s hs
    have orth : ⟪e a, e i⟫ = 0 := by simp [e,EuclideanSpace.inner_single_left,PiLp.single_apply,ha,ha.symm]
    constructor
    · have hsq := norm_add_sq_real (y • e a) (s • e i)
      rw [norm_smul,norm_smul,ne,ne,Real.norm_eq_abs,Real.norm_eq_abs,hs,abs_of_nonneg hy0,
        real_inner_smul_left,real_inner_smul_right,orth] at hsq
      nlinarith [norm_nonneg (y • e a + s • e i)]
    · rw [dist_eq_norm, show y • e a + s • e i - r • e a = (y-r) • e a + s • e i by module]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul,norm_smul,ne,ne,Real.norm_eq_abs,Real.norm_eq_abs,hs,abs_of_neg (by linarith : y-r<0)]
      linarith
  refine ⟨y,hyr,h t (abs_of_pos ht0),?_⟩
  simpa only [neg_smul, sub_eq_add_neg] using h (-t) (by rw [abs_neg,abs_of_pos ht0])

theorem cap (d n : ℕ) (hd : 2 ≤ d) (hn : d < n) (r ε : ℝ) (hr : 0 < r) (he : 0 < ε) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      (∀ i, ‖p i‖ = r) ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ (∀ i j, dist (p i) (p j) < ε) := by
  classical
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hb : b ≠ a := by simp [a,b]
  let S := points a r ε
  have hp : 0 < min r (ε / 4) := lt_min hr (by positivity)
  have hi : S.Infinite := by
    apply Set.Infinite.of_image (f := fun x : V d => x b)
    apply (Ioo_infinite hp).mono
    intro t ht
    obtain ⟨y,_,h,_⟩ := cap_pair hb ht
    refine ⟨_,h,?_⟩
    simp [e, PiLp.single_apply,hb,hb.symm]
  have hspan : affineSpan ℝ S = ⊤ := by
    let A := affineSpan ℝ S
    have hc : r • e a ∈ A := by
      apply subset_affineSpan ℝ S
      exact ⟨by rw [norm_smul, ne, Real.norm_eq_abs, abs_of_pos hr,mul_one], by rw [dist_self]; positivity⟩
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty (s := A) ⟨_,hc⟩).mp
    obtain ⟨t,ht,ht'⟩ := exists_between hp
    have hdir : ∀ i : Fin d, i ≠ a → e i ∈ A.direction ∧ e a ∈ A.direction := by
      intro i hia
      obtain ⟨y,hy,h₁,h₂⟩ := cap_pair hia (show t ∈ Ioo 0 (min r (ε / 4)) from ⟨ht,ht'⟩)
      have hm : y • e a + t • e i - r • e a ∈ A.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S h₁) hc
      have hn' : y • e a - t • e i - r • e a ∈ A.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S h₂) hc
      constructor
      · apply (A.direction.smul_mem_iff (show 2*t ≠ 0 by positivity)).mp
        convert A.direction.sub_mem hm hn' using 1
        module
      · apply (A.direction.smul_mem_iff (show 2*(y-r) ≠ 0 by linarith)).mp
        convert A.direction.add_mem hm hn' using 1
        module
    let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    refine top_unique ?_
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change EuclideanSpace.basisFun (Fin d) ℝ i ∈ A.direction
    rw [EuclideanSpace.basisFun_apply]
    by_cases h : i = a
    · subst i; exact (hdir b hb).2
    · exact (hdir i h).1
  obtain ⟨p,hin,hmem,hfull⟩ := capExtract d n hn S hi hspan
  refine ⟨p,hin,fun i => (hmem i).1,hfull,?_⟩
  intro i j
  apply lt_of_le_of_lt (dist_triangle_right (p i) (p j) (r • e a))
  linarith [(hmem i).2,(hmem j).2]

end
end ELV

