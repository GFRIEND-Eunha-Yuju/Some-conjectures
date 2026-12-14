import Q472.Arithmetic.SafeTail

/-!
# Reading the common limit from a finite integer list

Collect the denominators and the integer coefficients of all the
annihilators in one list. Repetitions and trailing zeroes are harmless.
Only coefficients through d have to be supplied for each polynomial.
-/

namespace Q472.Arithmetic.Catalog

open Q472.Arithmetic.Certificates

def limit (entries : List ℤ) : ℕ :=
  1 + (entries.map Int.natAbs).sum

def square (entries : List ℤ) (d w h t u : ℕ) : ℕ :=
  SafeTail.bound (limit entries) d w h t u

private theorem entry_le {a : ℤ} {entries : List ℤ} (ha : a ∈ entries) :
    a.natAbs ≤ (entries.map Int.natAbs).sum := by
  induction entries with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem annihilator {entries : List ℤ} {z : ℂ} (f : Polynomial ℤ) (hf : f ≠ 0)
    (hr : f.eval₂ (Int.castRingHom ℂ) z = 0)
    (hc : ∀ k ∈ f.support, f.coeff k ∈ entries) : Annihilator (limit entries) z := by
  refine ⟨f, hf, ?_, hr⟩
  intro k
  by_cases h : f.coeff k = 0
  · simp [h]
  · exact (entry_le (hc k (Polynomial.mem_support_iff.mpr h))).trans (Nat.le_add_left _ _)

theorem annihilator_zero (entries : List ℤ) : Annihilator (limit entries) 0 := by
  refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_, by simp⟩
  intro k
  rw [Polynomial.coeff_X]
  split <;> simp [limit]

variable {K : Type*} [Field K] [NumberField K]

open NumberField

theorem numerator {entries : List ℤ} {n : ℕ} {x : K} (y : 𝓞 K)
    (hn : 0 < n) (hmem : (n : ℤ) ∈ entries) (he : (n : K) * x = (y : K))
    (hy : ∀ σ : K →+* ℂ, Annihilator (limit entries) (σ (y : K))) :
    Upper (limit entries) x := by
  have hsize : n ≤ (entries.map Int.natAbs).sum := by simpa using entry_le hmem
  exact ⟨n, y, hn, hsize.trans ((Nat.le_add_left _ 1).trans (Nat.le_succ _)), he, hy⟩

theorem upper_zero (entries : List ℤ) : Upper (limit entries) (0 : K) := by
  refine ⟨1, 0, by decide, Nat.succ_pos _, by simp, ?_⟩
  intro σ
  simpa using annihilator_zero entries

theorem upper_coeff (entries : List ℤ) (p : Polynomial K) {d : ℕ}
    (hd : p.natDegree ≤ d)
    (h : ∀ k ≤ d, Upper (limit entries) (p.coeff k)) :
    ∀ k, Upper (limit entries) (p.coeff k) := by
  intro k
  rcases le_or_gt k d with hkd | hkd
  · exact h k hkd
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hkd)]
    exact upper_zero entries

theorem cross (entries : List ℤ) (σ : K →+* ℂ) (p : Polynomial K) {d : ℕ}
    (hd : p.natDegree ≤ d)
    (h : ∀ k ≤ d, Upper (limit entries) (p.coeff k))
    (hv : ∀ k ≤ d, Annihilator (limit entries) (σ (p.coeff k)))
    (hi : ∀ k ≤ d, Annihilator (limit entries) ((σ (p.coeff k))⁻¹)) :
    SafeTail.Cross σ (limit entries) d p := by
  refine ⟨hd, upper_coeff entries p hd h, ?_, ?_⟩
  · intro k
    rcases le_or_gt k d with hkd | hkd
    · exact hv k hkd
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hkd), map_zero]
      exact annihilator_zero entries
  · intro k
    rcases le_or_gt k d with hkd | hkd
    · exact hi k hkd
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hkd), map_zero, inv_zero]
      exact annihilator_zero entries

/-- The size condition to pass to Tail.matching. -/
theorem beyond {I J : Type*} [Fintype I] [Fintype J]
    {σ : K →+* ℂ} {entries : List ℤ} {d w h n m : ℕ}
    {a : I → Kˣ} {b : J → Kˣ} {i : I} {j : J}
    {p q : I → J → Polynomial K} {r : I ⊕ J → Polynomial K}
    (data : SafeTail.Data σ (limit entries) d a b i j p q r)
    (hw : Module.finrank ℚ K ≤ w)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    {H : ℝ} (hH : H ≤ (h : ℝ))
    (hgt : square entries d w h (Fintype.card I) (Fintype.card J) < max n m) :
    Tail.bound σ a b i j p q r H < max n m :=
  (SafeTail.bound_le data hw ha hb hl hr hH).trans_lt hgt

end Q472.Arithmetic.Catalog
