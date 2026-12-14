import Mathlib
import Q476.GeomGraded

/-!
# Multihomogenization on the common unit chart

At addition, multiply each summand by the product of pivot powers with
the degrees of the other summand. This keeps its values on the chart and
gives both terms the same multidegree, even if one of them is zero.
-/

namespace Q476.GeomChartPad

open MvPolynomial GeomGraded

variable {K J : Type*} [Field K] [Fintype J]

private theorem outer_power (i : Fin 2) (j : J) (n : ℕ) :
    HasDegrees ((X (Sum.inl ⟨i, j⟩) :
      MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K) ^ n)
      (fun k => if k = i then n else 0) 0 := by
  classical
  intro e he
  rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at he
  subst e
  constructor
  · intro k
    by_cases h : k = i
    · subst k
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha
        have hne : (Sum.inl ⟨i, a⟩ : Sigma (fun _ : Fin 2 => J) ⊕ J) ≠ Sum.inl ⟨i, j⟩ :=
          fun eq => ha (congrArg (fun t : Sigma (fun _ : Fin 2 => J) => t.2) (Sum.inl.inj eq))
        simp [hne]
      · simp
    · simp only [if_neg h]
      apply Finset.sum_eq_zero
      intro a _
      have hne : (Sum.inl ⟨k, a⟩ : Sigma (fun _ : Fin 2 => J) ⊕ J) ≠ Sum.inl ⟨i, j⟩ :=
        fun eq => h (congrArg Sigma.fst (Sum.inl.inj eq))
      simp [hne]
  · simp

private theorem variable_degree (v : Sigma (fun _ : Fin 2 => J) ⊕ J) :
    ∃ d m, HasDegrees (X v : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K) d m := by
  rcases v with ⟨i, j⟩ | j
  · exact ⟨(fun k => if k = i then 1 else 0), 0,
      by simpa only [pow_one] using outer_power (K := K) i j 1⟩
  · refine ⟨0, 1, ?_⟩
    simpa only [pow_one] using y_pow_degrees (K := K) (D := fun _ : Fin 2 => J) j 1

private noncomputable def pad (j₀ : J) (d : Fin 2 → ℕ) (m : ℕ) :
    MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K :=
  X (Sum.inl ⟨0, j₀⟩) ^ d 0 * X (Sum.inl ⟨1, j₀⟩) ^ d 1 * X (Sum.inr j₀) ^ m

private theorem pad_degree (j₀ : J) (d : Fin 2 → ℕ) (m : ℕ) :
    HasDegrees (pad (K := K) j₀ d m) d m := by
  have eq : (fun k : Fin 2 => if k = 0 then d 0 else 0) +
      (fun k : Fin 2 => if k = 1 then d 1 else 0) = d := by
    funext k
    fin_cases k <;> simp
  simpa only [pad, eq, add_zero, zero_add] using
    ((outer_power (K := K) 0 j₀ (d 0)).mul (outer_power 1 j₀ (d 1))).mul
      (y_pow_degrees (D := fun _ : Fin 2 => J) j₀ m)

omit [Fintype J] in
private theorem eval_pad (j₀ : J) (d : Fin 2 → ℕ) (m : ℕ)
    (x : Fin 2 → J → K) (y : J → K) (hx : ∀ i, x i j₀ = 1) (hy : y j₀ = 1) :
    eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J) x y) (pad j₀ d m) = 1 := by
  simp [pad, GeomLocal.coordinates, hx, hy]

/-- A polynomial and its multihomogeneous representative have identical
values when the three selected coordinates are all one. -/
theorem exists_pad (p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K) (j₀ : J) :
    ∃ (d : Fin 2 → ℕ) (m : ℕ) (q : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K),
      HasDegrees (D := fun _ : Fin 2 => J) q d m ∧
      ∀ (x : Fin 2 → J → K) (y : J → K), (∀ i, x i j₀ = 1) → y j₀ = 1 →
        eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J) x y) p =
        eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J) x y) q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, C a, ?_, fun _ _ _ _ => rfl⟩
    intro e he
    have hz : e = 0 := by
      by_contra h
      apply (MvPolynomial.mem_support_iff.mp he)
      simp [MvPolynomial.coeff_C, Ne.symm h]
    subst e
    simp
  | add u v hu hv =>
    obtain ⟨d, m, q, hq, eu⟩ := hu
    obtain ⟨e, n, r, hr, ev⟩ := hv
    refine ⟨d + e, m + n, q * pad j₀ e n + pad j₀ d m * r, ?_, ?_⟩
    · apply mem_polynomials_iff.mp
      exact Submodule.add_mem _ (mem_polynomials_iff.mpr (hq.mul (pad_degree j₀ e n)))
        (mem_polynomials_iff.mpr ((pad_degree j₀ d m).mul hr))
    · intro x y hx hy
      rw [map_add, map_add, map_mul, map_mul, eval_pad j₀ e n x y hx hy,
        eval_pad j₀ d m x y hx hy, mul_one, one_mul, eu x y hx hy, ev x y hx hy]
  | mul_X u v hu =>
    obtain ⟨d, m, q, hq, eu⟩ := hu
    obtain ⟨e, n, hv⟩ := variable_degree (K := K) v
    refine ⟨d + e, m + n, q * X v, hq.mul hv, ?_⟩
    intro x y hx hy
    rw [map_mul, map_mul, eu x y hx hy]

end Q476.GeomChartPad
