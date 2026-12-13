import DegreeBase

open Filter Asymptotics Finset
namespace Guy

theorem deg_pi {n : ℕ} (i : Fin n) :
    deg i + Nat.primeCounting (i.val + 1) = Nat.primeCounting (i.val + 1 + n) := by
  simp only [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [show i.val + 1 + n + 1 = (i.val + 1 + 1) + n by omega, Finset.range_add (i.val + 1 + 1) n,
      Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Nat.add_comm]
    congr 1
    unfold deg
    apply Finset.card_bij (fun (j : Fin n) _ => i.val + 1 + 1 + j.val)
    · intro j hj
      obtain ⟨_, hp⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩,
        by convert hp using 1; omega⟩
    · intro a _ b _ hab
      exact Fin.ext (by omega)
    · intro x hx
      obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      refine ⟨⟨j,mem_range.mp hj⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      change Nat.Prime (i.val + 1 + 1 + j) at hp
      change Nat.Prime (i.val + j + 2)
      convert hp using 1; omega
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have ha' := mem_range.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (mem_filter.mp hb).1
    change i.val + 1 + 1 + j < i.val + 1 + 1 at ha'
    omega


theorem uniform_pi (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ 2*n →
    |(Nat.primeCounting k : ℝ) * Real.log n - k| ≤ 6 * ε * n := by
  have h : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (nhds 1) := by
    apply (isEquivalent_iff_tendsto_one _).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h₁ := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  norm_num [Function.comp_def] at h₁
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((h₁.eventually (Metric.ball_mem_nhds _ he)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop ((1 + ε) / ε))))
  let B : ℝ := Nat.primeCounting (K+2) + (K : ℝ) + 2
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop (K+2),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Real.isLittleO_log_id_atTop.bound (div_pos he hB))] with n hn hl hs
  intro k hk
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change 1 ≤ Real.log n at hl
  have hl' : 0 < Real.log n := by linarith
  by_cases hkk : K+2 ≤ k
  · have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk2 : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
    obtain ⟨h1,h2⟩ := hK k (by omega)
    change (1 + ε) / ε ≤ Real.log k at h2
    have h3 := (div_le_iff₀ he).mp h2
    rw [Real.dist_eq, div_div_eq_mul_div, show (Nat.primeCounting k : ℝ)*Real.log k / k - 1 = ((Nat.primeCounting k : ℝ)*Real.log k - k)/k by field_simp] at h1
    rw [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0] at h1
    have hp : (Nat.primeCounting k : ℝ) ≤ ε*k := by
      have hlog : 0 < Real.log k := lt_of_lt_of_le (by positivity) h2
      apply le_of_mul_le_mul_right _ hlog
      nlinarith [(abs_lt.mp h1).2, mul_le_mul_of_nonneg_right h3 hk0.le]
    have hu := Real.log_le_sub_one_of_pos (div_pos hn' hk0)
    have hd := Real.log_le_sub_one_of_pos (div_pos hk0 hn')
    rw [Real.log_div hn'.ne' hk0.ne'] at hu
    rw [Real.log_div hk0.ne' hn'.ne'] at hd
    have hx : (Real.log n - Real.log k) * k ≤ n := by
      exact (le_div_iff₀ hk0).mp (by linarith : Real.log n - Real.log k ≤ (n : ℝ)/k) |>.trans le_rfl
    have hy : Real.log k - Real.log n ≤ 1 := by
      linarith [(div_le_iff₀ hn').2 hk2]
    have hp0 : 0 ≤ (Nat.primeCounting k : ℝ) := by positivity
    have hu' := mul_le_mul_of_nonneg_right (show Real.log n - Real.log k ≤ (n:ℝ)/k by linarith) hp0
    have hu'' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n:ℝ)/k by positivity)
    rw [show (n:ℝ)/k * (ε*k) = ε*n by field_simp] at hu''
    apply abs_le.mpr
    constructor <;> nlinarith [abs_lt.mp h1 |>.1, abs_lt.mp h1 |>.2, mul_le_mul_of_nonneg_left hk2 he.le,
      mul_le_mul_of_nonneg_right hy hp0]
  · simp only [Real.norm_eq_abs, abs_of_pos hl', abs_of_pos hn', id_eq] at hs
    have hm : (Nat.primeCounting k:ℝ) ≤ B := by
      have : (Nat.primeCounting k:ℝ) ≤ (Nat.primeCounting (K+2):ℝ) := by exact_mod_cast Nat.monotone_primeCounting (by omega : k ≤ K+2)
      unfold B; linarith [Nat.cast_nonneg (α:=ℝ) K]
    have hkB : (k:ℝ) ≤ B := by
      have : (k:ℝ) ≤ K + 2 := by exact_mod_cast (by omega : k ≤ K+2)
      unfold B; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting (K+2))]
    rw [div_mul_eq_mul_div] at hs
    have ht := (le_div_iff₀ hB).mp hs
    apply abs_le.mpr
    constructor
    · nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting k), mul_le_mul_of_nonneg_left hl hB.le]
    · nlinarith [mul_le_mul_of_nonneg_right hm hl'.le, Nat.cast_nonneg (α:=ℝ) k]
end Guy

