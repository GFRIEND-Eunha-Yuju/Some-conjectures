import QCircleSpan

/-! The chord lengths of an odd regular polygon. -/
noncomputable section
namespace ELV

open Real

private def onCircle (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos x, Real.sin x]

private lemma onCircle_unit (x : ℝ) : ‖onCircle x‖ = 1 := by
  have h : ‖onCircle x‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, onCircle,
      Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (onCircle x)]

private lemma onCircle_dist (x y : ℝ) :
    dist (onCircle x) (onCircle y) = Real.sqrt (2 - 2 * Real.cos (y - x)) := by
  have h : dist (onCircle x) (onCircle y) ^ 2 = 2 - 2 * Real.cos (y - x) := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.cos_sub]
    simp [onCircle, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  rw [← h, Real.sqrt_sq dist_nonneg]

private def central (k i : ℕ) : ℝ := 2 * Real.pi * i / (2 * (k : ℝ) + 1)
private def chordLen (k i : ℕ) : ℝ := Real.sqrt (2 - 2 * Real.cos (central k i))

private lemma central_mem {k i : ℕ} (hi : i ≤ k) :
    central k i ∈ Set.Icc 0 Real.pi := by
  unfold central
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  have h : (i : ℝ) ≤ k := by exact_mod_cast hi
  nlinarith [Real.pi_pos]

private lemma chord_strict {k i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    chordLen k i < chordLen k j := by
  have lt : central k i < central k j := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij) (by positivity)) (by positivity)
  have c := Real.strictAntiOn_cos (central_mem (hij.le.trans hj)) (central_mem hj) lt
  apply Real.sqrt_lt_sqrt
  · linarith [Real.cos_le_one (central k i)]
  · linarith

private lemma chord_pos {k i : ℕ} (h : 0 < i) (hi : i ≤ k) : 0 < chordLen k i := by
  simpa [chordLen, central] using chord_strict h hi

private lemma chord_large {k : ℕ} (hk : 1 ≤ k) : 1 < chordLen k k := by
  have ha : Real.pi / 2 < central k k := by
    unfold central
    apply (lt_div_iff₀ (by positivity)).2
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have c := Real.strictAntiOn_cos (show Real.pi / 2 ∈ Set.Icc 0 Real.pi from
    ⟨by positivity, by linarith [Real.pi_pos]⟩) (central_mem (le_refl k)) ha
  rw [Real.cos_pi_div_two] at c
  unfold chordLen
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private lemma chord_formula (k i j : ℕ) (h : i ≤ j) :
    dist (onCircle (central k i)) (onCircle (central k j)) = chordLen k (j - i) := by
  rw [onCircle_dist]
  unfold chordLen central
  rw [Nat.cast_sub h, mul_sub, sub_div]

private lemma chord_flip (k m : ℕ) (hm : m ≤ 2 * k + 1) :
    chordLen k (2 * k + 1 - m) = chordLen k m := by
  have eq : central k (2 * k + 1 - m) = 2 * Real.pi - central k m := by
    unfold central
    rw [Nat.cast_sub hm]
    push_cast
    have h : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  unfold chordLen
  rw [eq, Real.cos_two_pi_sub]

private lemma chord_exists {k i j : ℕ} (hi : i < 2 * k + 1) (hj : j < 2 * k + 1)
    (hne : i ≠ j) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ dist (onCircle (central k i)) (onCircle (central k j)) =
      chordLen k m := by
  wlog h : i ≤ j generalizing i j
  · rw [dist_comm]
    exact this hj hi hne.symm (by omega)
  rw [chord_formula k i j h]
  by_cases hsmall : j - i ≤ k
  · exact ⟨j-i, by omega, hsmall, rfl⟩
  · exact ⟨2*k+1-(j-i), by omega, by omega, (chord_flip k (j-i) (by omega)).symm⟩

theorem polygon (k : ℕ) (hk : 1 ≤ k) :
    ∃ (p : Fin (2*k+1) → EuclideanSpace ℝ (Fin 2)) (D : Finset ℝ),
      Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧ affineSpan ℝ (Set.range p) = ⊤ ∧
      D.card = k ∧ (∀ t ∈ D, 0 < t) ∧
      (∀ t : ℝ, t ∈ D ↔ ∃ i j, i ≠ j ∧ dist (p i) (p j) = t) ∧
      (∃ t ∈ D, 1 < t) := by
  classical
  let p : Fin (2*k+1) → EuclideanSpace ℝ (Fin 2) := fun i => onCircle (central k i)
  let D := (Finset.Icc 1 k).image (chordLen k)
  have unit : ∀ i, ‖p i‖ = 1 := fun _ => onCircle_unit _
  have inj : Function.Injective p := by
    intro i j he
    by_contra hne
    obtain ⟨m, hm, hmk, hd⟩ := chord_exists i.isLt j.isLt (fun h => hne (Fin.ext h))
    change dist (p i) (p j) = _ at hd
    rw [he, dist_self] at hd
    exact (chord_pos hm hmk).ne hd
  refine ⟨p, D, inj, unit, circleSpan (by omega) p inj unit, ?_, ?_, ?_, ?_⟩
  · have hmono : StrictMonoOn (chordLen k) (↑(Finset.Icc 1 k) : Set ℕ) :=
      fun _ _ _ hj h => chord_strict h (Finset.mem_Icc.mp hj).2
    unfold D
    rw [Finset.card_image_of_injOn hmono.injOn, Nat.card_Icc]
    omega
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
    exact chord_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  · intro t
    constructor
    · intro ht
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      refine ⟨⟨0, by omega⟩, ⟨m, by omega⟩, ?_, ?_⟩
      · intro h
        have e : 0 = m := congrArg Fin.val h
        omega
      · exact chord_formula k 0 m (Nat.zero_le m)
    · rintro ⟨i, j, hne, rfl⟩
      obtain ⟨m, hm, hmk, hd⟩ := chord_exists i.isLt j.isLt (fun h => hne (Fin.ext h))
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, hmk⟩, hd.symm⟩
  · exact ⟨chordLen k k, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩),
      chord_large hk⟩

end ELV

