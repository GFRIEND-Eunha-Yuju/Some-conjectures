import Mathlib

namespace Q475

private theorem integral_coeff_of_den_dvd (q : ℚ) (N : ℕ) (h : q.den ∣ N) :
    ∃ m : ℤ, (N : ℂ) * (q : ℂ) = (m : ℂ) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨(t : ℤ) * q.num, ?_⟩
  have hden : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp <;> ring

/-- One positive multiplier clears the rational coordinates of all generators
and hence of their entire additive subgroup. -/
theorem generator_clear {n r : ℕ} (s : Finset (Fin n → ℂ)) (β : Fin r → ℂ)
    (h : ∀ x ∈ s, ∀ i, x i ∈ Submodule.span ℚ
      (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ AddSubgroup.closure (↑s : Set (Fin n → ℂ)),
      ∃ M : Fin n → Fin r → ℤ, ∃ k : Fin n → ℤ, ∀ i,
        (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
          (k i : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  let b : Fin (r + 1) → ℂ := Fin.cons (2 * Real.pi * Complex.I : ℂ) β
  have hcoeff (x : ↥s) (i : Fin n) :
      ∃ c : Fin (r + 1) → ℚ, ∑ j, c j • b j = x.val i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (h x.val x.property i)
  choose c hc using hcoeff
  let d : ↥s × Fin n × Fin (r + 1) → ℕ := fun a => (c a.1 a.2.1 a.2.2).den
  let N : ℕ := ∏ a, d a
  have hpos : 0 < N := Finset.prod_pos fun a _ => (c a.1 a.2.1 a.2.2).den_pos
  have hgen (x : ↥s) (i : Fin n) :
      (N : ℂ) * x.val i ∈ Submodule.span ℤ (Set.range b) := by
    rw [← hc x i, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hd : (c x i j).den ∣ N :=
      Finset.dvd_prod_of_mem d (Finset.mem_univ (x, i, j))
    obtain ⟨m, hm⟩ := integral_coeff_of_den_dvd (c x i j) N hd
    rw [Rat.smul_def, ← mul_assoc, hm, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ m (Submodule.subset_span (Set.mem_range_self j))
  have hclosure (x : Fin n → ℂ) (hx : x ∈ AddSubgroup.closure (↑s : Set (Fin n → ℂ)))
      (i : Fin n) : (N : ℂ) * x i ∈ Submodule.span ℤ (Set.range b) := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hgen ⟨x, hx⟩ i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Pi.add_apply, mul_add]
      exact Submodule.add_mem _ hx hy
    | neg x _ hx =>
      rw [Pi.neg_apply, mul_neg]
      exact Submodule.neg_mem _ hx
  refine ⟨N, hpos, ?_⟩
  intro x hx
  have hrepr (i : Fin n) := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hclosure x hx i)
  choose m hm using hrepr
  refine ⟨fun i j => m i j.succ, fun i => m i 0, ?_⟩
  intro i
  rw [← hm i, Fin.sum_univ_succ, add_comm]
  simp only [b, Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul]

end Q475
