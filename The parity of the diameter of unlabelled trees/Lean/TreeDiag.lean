import Mathlib

namespace Walsh
open PowerSeries Finset

private lemma diag_pos {D : PowerSeries ℝ} (hd : ∀ i, coeff i D = 0 ∨ 1 ≤ coeff i D)
    (i : ℕ) : 0 ≤ (i : ℝ) * coeff i D :=
  mul_nonneg (by positivity) (by rcases hd i with h|h <;> linarith)

private lemma diag_piece (D B P : PowerSeries ℝ)
    (hd : ∀ i, coeff i D = 0 ∨ 1 ≤ coeff i D)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (hp : ∀ i, 0 ≤ coeff i P) (s n : ℕ) (hs : 0 < s)
    (hp2 : ∀ i, coeff i D ≤ coeff (s*i) P)
    (T : Finset ℕ) (ht : ∀ i ∈ T, i ∣ n ∧ s*i < n) :
    ∑ i ∈ T, (i : ℝ) * coeff i D ≤ coeff n (P * B) := by
  rw [coeff_mul]
  let f : ℕ → ℕ × ℕ := fun i => (s*i, n-s*i)
  let g : ℕ × ℕ → ℝ := fun p => coeff p.1 P * coeff p.2 B
  have hinj : Set.InjOn f ↑T := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst e)
  have sub : T.image f ⊆ antidiagonal n := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp'
    exact mem_antidiagonal.mpr (Nat.add_sub_of_le (ht i hi).2.le)
  calc
    _ ≤ ∑ i ∈ T, g (f i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hdiv, hlt⟩ := ht i hi
      have hmem : i ∈ (n-s*i).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_sub hdiv (dvd_mul_left i s), by omega⟩
      have hle : (i : ℝ) * coeff i D ≤ coeff (n-s*i) B := by
        rw [hb]
        exact Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * coeff j D)
          (fun j _ => diag_pos hd j) hmem
      change _ ≤ coeff (s*i) P * coeff (n-s*i) B
      rcases hd i with hz|ho
      · rw [hz, mul_zero] at hle ⊢
        exact mul_nonneg (hp _) hle
      · exact hle.trans (le_mul_of_one_le_left ((diag_pos hd i).trans hle) (ho.trans (hp2 i)))
    _ = ∑ p ∈ T.image f, g p := (Finset.sum_image hinj).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      apply mul_nonneg (hp _)
      rw [hb]
      exact Finset.sum_nonneg fun j _ => diag_pos hd j

private lemma diag_first (D B : PowerSeries ℝ)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (n : ℕ) (hn : n ≠ 0) :
    coeff n B = (n : ℝ) * coeff n D + ∑ i ∈ n.divisors.erase n, (i : ℝ) * coeff i D := by
  rw [hb]
  exact (Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩)).symm

private lemma diag_split (D B : PowerSeries ℝ)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ T : Finset ℕ, (∀ i ∈ T, i ∣ n ∧ 2*i < n) ∧
    coeff n B = (n : ℝ) * coeff n D +
      (if Even n then ((n / 2 : ℕ) : ℝ) * coeff (n / 2) D else 0) +
      ∑ i ∈ T, (i : ℝ) * coeff i D := by
  have aux : ∀ i ∈ n.divisors.erase n, i ∣ n ∧ 2*i ≤ n := by
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    have hd := (Nat.mem_divisors.mp hm).1
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have hh := Nat.le_of_dvd (show 0 < n-i by omega) (Nat.dvd_sub hd (dvd_refl i))
    exact ⟨hd, by omega⟩
  rw [diag_first D B hb n hn]
  by_cases he : Even n
  · obtain ⟨k, hk⟩ := he
    have hm : n/2 ∈ n.divisors.erase n :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨⟨2, by omega⟩, hn⟩⟩
    refine ⟨(n.divisors.erase n).erase (n/2), ?_, ?_⟩
    · intro i hi
      obtain ⟨hne, h⟩ := Finset.mem_erase.mp hi
      obtain ⟨hd, hl⟩ := aux i h
      exact ⟨hd, by omega⟩
    · rw [ite_eq_left (show Even n from ⟨k, hk⟩), add_assoc, Finset.add_sum_erase _ (fun i : ℕ => (i : ℝ) * coeff i D) hm]
  · refine ⟨n.divisors.erase n, ?_, by rw [ite_eq_right he, add_zero]⟩
    intro i hi
    obtain ⟨hd, hl⟩ := aux i hi
    exact ⟨hd, lt_of_le_of_ne hl (fun e => he ⟨i, by omega⟩)⟩

theorem diag_one (D B : PowerSeries ℝ)
    (hd : ∀ i, coeff i D = 0 ∨ 1 ≤ coeff i D)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (n : ℕ) : coeff n B ≤ (n : ℝ) * coeff n D + coeff n (D * B) := by
  by_cases hn : n = 0
  · subst n
    have hB0 : constantCoeff B = 0 := by rw [← coeff_zero_eq_constantCoeff, hb]; simp
    simp [coeff_zero_eq_constantCoeff, hB0]
  rw [diag_first D B hb n hn]
  apply add_le_add_right
  apply diag_piece D B D hd hb (fun i => by rcases hd i with h|h <;> linarith) 1 n
    (by decide) (by simp)
  intro i hi
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
  have hdv := (Nat.mem_divisors.mp hm).1
  exact ⟨hdv, by simpa using lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) hne⟩

theorem diag_two (D B P : PowerSeries ℝ)
    (hd : ∀ i, coeff i D = 0 ∨ 1 ≤ coeff i D)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (hp : ∀ i, 0 ≤ coeff i P) (hp2 : ∀ i, coeff i D ≤ coeff (2*i) P)
    (n : ℕ) : coeff n B ≤ (n : ℝ) * coeff n D +
      (if Even n then ((n / 2 : ℕ) : ℝ) * coeff (n / 2) D else 0) + coeff n (P * B) := by
  by_cases hn : n = 0
  · subst n
    have hB0 : constantCoeff B = 0 := by rw [← coeff_zero_eq_constantCoeff, hb]; simp
    simp [coeff_zero_eq_constantCoeff, hB0]
  obtain ⟨T, ht, h⟩ := diag_split D B hb n hn
  rw [h]
  exact add_le_add le_rfl (diag_piece D B P hd hb hp 2 n (by decide) hp2 T ht)

theorem diag_lower (D B : PowerSeries ℝ)
    (hd : ∀ i, coeff i D = 0 ∨ 1 ≤ coeff i D)
    (hb : ∀ n : ℕ, coeff n B = ∑ i ∈ n.divisors, (i : ℝ) * coeff i D)
    (n : ℕ) : (n : ℝ) * coeff n D +
      (if Even n then ((n / 2 : ℕ) : ℝ) * coeff (n / 2) D else 0) ≤ coeff n B := by
  by_cases hn : n = 0
  · subst n; simp [hb]
  obtain ⟨T, ht, h⟩ := diag_split D B hb n hn
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => diag_pos hd i)
end Walsh


