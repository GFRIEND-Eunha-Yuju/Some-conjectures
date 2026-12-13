import Mathlib
namespace ELV
set_option maxHeartbeats 3000000

private abbrev Plane5 := EuclideanSpace ℝ (Fin 2)
private noncomputable def pt5 (a b : ℝ) : Plane5 := !₂[a,b]

private lemma norm5 (a b : ℝ) : ‖pt5 a b‖ ^ 2 = a^2+b^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt5]

private lemma dist5 (a b c d : ℝ) :
    dist (pt5 a b) (pt5 c d) ^ 2 = (a-c)^2+(b-d)^2 := by
  rw [dist_eq_norm, ← norm5]
  congr 2
  ext i
  fin_cases i <;> simp [pt5]

private lemma span5 (S : AffineSubspace ℝ Plane5) (a b : ℝ)
    (ha : a < 1) (hb : 0 < b) (u : pt5 1 0 ∈ S) (v : pt5 a b ∈ S)
    (w : pt5 a (-b) ∈ S) : S = ⊤ := by
  apply top_unique
  intro z _
  have hm : pt5 a 0 ∈ S := by
    convert S.smul_vsub_vadd_mem (1/2 : ℝ) v w w using 1
    ext i
    fin_cases i <;> simp [pt5] <;> ring
  have hn : pt5 (z 0) 0 ∈ S := by
    convert S.smul_vsub_vadd_mem ((z 0 - a)/(1-a)) u hm hm using 1
    ext i
    fin_cases i <;> simp [pt5]
    field_simp [sub_pos.mpr ha]
    <;> ring
  convert S.smul_vsub_vadd_mem (z 1 / b) v hm hn using 1
  ext i
  fin_cases i <;> simp [pt5, hb.ne']

theorem pentagon_exists : ∃ x : Fin 5 → EuclideanSpace ℝ (Fin 2), Function.Injective x ∧
    affineSpan ℝ (Set.range x) = ⊤ ∧ (∀ i, ‖x i‖ = 1) ∧
    (∀ i j, i ≠ j → dist (x i) (x j) ^ 2 = (5 - Real.sqrt 5) / 2 ∨
      dist (x i) (x j) ^ 2 = (5 + Real.sqrt 5) / 2) ∧
    ∃ i j, dist (x i) (x j) ^ 2 = (5 + Real.sqrt 5) / 2 := by
  let r := Real.sqrt 5
  let b := Real.sqrt ((5 + r) / 8)
  have hr : r^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by unfold r; positivity
  have hr5 : r < 5 := by nlinarith
  have hb0 : 0 < b := by unfold b; positivity
  have hb : b^2 = (5+r)/8 := Real.sq_sqrt (by positivity)
  have hb1 : r*b^2 = (5*r+5)/8 := by rw [hb]; linarith
  have hb2 : r^2*b^2 = 5*(5+r)/8 := by rw [hr,hb]; ring
  let x : Fin 5 → Plane5 := ![pt5 1 0, pt5 ((r-1)/4) b, pt5 ((r-1)/4) (-b),
    pt5 (-(r+1)/4) ((r-1)/2*b), pt5 (-(r+1)/4) (-((r-1)/2*b))]
  have hd : ∀ i j : Fin 5, i < j → dist (x i) (x j) ^ 2 = (5 - r) / 2 ∨
      dist (x i) (x j) ^ 2 = (5 + r) / 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    all_goals simp [x, dist5]
    all_goals first | (left; linarith only [hr,hb,hb1,hb2]) | (right; linarith only [hr,hb,hb1,hb2])
  have hd' : ∀ i j, i ≠ j → dist (x i) (x j) ^ 2 = (5 - r) / 2 ∨
      dist (x i) (x j) ^ 2 = (5 + r) / 2 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · rw [dist_comm]; exact hd j i h
  refine ⟨x, ?_, ?_, ?_, hd', 1, 2, ?_⟩
  · intro i j h
    by_contra hij
    have h' := hd' i j hij
    rw [h,dist_self] at h'
    rcases h' with h' | h' <;> linarith
  · refine span5 _ ((r-1)/4) b (by linarith) hb0 ?_ ?_ ?_
    · exact subset_affineSpan ℝ _ (Set.mem_range_self (f := x) 0)
    · exact subset_affineSpan ℝ _ (Set.mem_range_self (f := x) 1)
    · exact subset_affineSpan ℝ _ (Set.mem_range_self (f := x) 2)
  · intro i
    have h : ‖x i‖ ^ 2 = 1 := by
      fin_cases i <;> simp [x,norm5] <;> linarith only [hr,hb,hb1,hb2]
    nlinarith [norm_nonneg (x i)]
  · change dist (pt5 ((r-1)/4) b) (pt5 ((r-1)/4) (-b)) ^ 2 = (5+r)/2
    rw [dist5]
    linarith
end ELV
