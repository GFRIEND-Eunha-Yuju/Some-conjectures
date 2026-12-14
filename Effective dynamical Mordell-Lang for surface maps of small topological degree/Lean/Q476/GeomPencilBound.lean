import Mathlib

/-! The Hilbert slope bounds the minimal-polynomial degree of the third
coordinate. The two parameters are algebraically independent over K. -/

namespace Q476.GeomPencilBound

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A family of two-variable monomials with distinct first exponents. -/
theorem row_independent (x : Fin 2 → E) (hx : AlgebraicIndependent K x)
    (s : ℕ) (k : Fin s → ℕ) :
    LinearIndependent K (fun j : Fin s => x 0 ^ j.val * x 1 ^ k j) := by
  let e : Fin s → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.single 0 j.val + Finsupp.single 1 (k j)
  have inj : Function.Injective e := by
    intro j l h
    have he := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    apply Fin.ext
    simpa [e, Finsupp.single_apply] using he
  have hind := (MvPolynomial.basisMonomials (Fin 2) K).linearIndependent.comp e inj
  have polynomial :
      ((MvPolynomial.basisMonomials (Fin 2) K : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K) ∘ e) =
      (fun j : Fin s => MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ k j) := by
    funext j
    rw [Function.comp_apply, MvPolynomial.coe_basisMonomials]
    simp only [e, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [polynomial] at hind
  have hmap := hind.map' (MvPolynomial.aeval x : MvPolynomial (Fin 2) K →ₐ[K] E).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, map_mul, map_pow,
    MvPolynomial.aeval_X] using hmap

/-- Group a relation by the exponent of a.  No lower bound on the remaining
exponent is needed for independence. -/
theorem rectangle_independent (a : E) (x : Fin 2 → E) (r : ℕ)
    (hx : AlgebraicIndependent K x)
    (h0 : LinearIndependent (IntermediateField.adjoin K (Set.range x))
      (fun i : Fin r => a ^ i.val)) (n s : ℕ) :
    LinearIndependent K (fun p : Fin r × Fin s =>
      a ^ p.1.val * x 0 ^ p.2.val * x 1 ^ (n - p.1.val - p.2.val)) := by
  classical
  let F := IntermediateField.adjoin K (Set.range x)
  have hxF (i : Fin 2) : x i ∈ F :=
    IntermediateField.subset_adjoin K (Set.range x) ⟨i, rfl⟩
  have powers (i : Fin 2) (m : ℕ) : x i ^ m ∈ F := by
    induction m with
    | zero => rw [pow_zero]; exact F.one_mem
    | succ m ih => rw [pow_succ]; exact F.mul_mem ih (hxF i)
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  let row (i : Fin r) : E := ∑ j : Fin s,
    c (i, j) • (x 0 ^ j.val * x 1 ^ (n - i.val - j.val))
  have mem (i : Fin r) : row i ∈ F := by
    apply F.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact F.mul_mem (F.algebraMap_mem (c (i, j)))
      (F.mul_mem (powers 0 j.val) (powers 1 (n - i.val - j.val)))
  let coeff (i : Fin r) : F := ⟨row i, mem i⟩
  have rel : ∑ i : Fin r, coeff i • a ^ i.val = 0 := by
    simp only [Algebra.smul_def]
    change ∑ i : Fin r, row i * a ^ i.val = 0
    rw [Fintype.sum_prod_type] at hc
    refine Eq.trans ?_ hc
    apply Finset.sum_congr rfl
    intro i _
    unfold row
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def]
    ring
  have vanish := Fintype.linearIndependent_iff.mp h0 coeff rel
  rintro ⟨i, j⟩
  have zero : row i = 0 := congrArg (fun z : F => (z : E)) (vanish i)
  exact Fintype.linearIndependent_iff.mp
    (row_independent x hx s (fun l => n - i.val - l.val)) (fun l => c (i, l)) zero j

/-- Restriction to all pairs with total exponent at most n. -/
theorem triangle_independent (a : E) (x : Fin 2 → E) (r : ℕ)
    (hx : AlgebraicIndependent K x)
    (h0 : LinearIndependent (IntermediateField.adjoin K (Set.range x))
      (fun i : Fin r => a ^ i.val)) (n : ℕ) :
    LinearIndependent K (fun p : {p : Fin r × Fin (n + 1) // p.1.val + p.2.val ≤ n} =>
      a ^ p.val.1.val * x 0 ^ p.val.2.val * x 1 ^ (n - p.val.1.val - p.val.2.val)) :=
  (rectangle_independent a x r hx h0 n (n + 1)).comp Subtype.val Subtype.val_injective

/-- A rectangle of size r(m+1) fits in total degree m+r. -/
theorem rectangle_bound (V : ℕ → Submodule K E) [∀ n, FiniteDimensional K (V n)]
    (a : E) (x : Fin 2 → E) (r : ℕ) (hx : AlgebraicIndependent K x)
    (h0 : LinearIndependent (IntermediateField.adjoin K (Set.range x))
      (fun i : Fin r => a ^ i.val))
    (mem : ∀ i j k : ℕ, a ^ i * x 0 ^ j * x 1 ^ k ∈ V (i + j + k)) (m : ℕ) :
    r * (m + 1) ≤ Module.finrank K (V (m + r)) := by
  let v : Fin r × Fin (m + 1) → V (m + r) := fun p =>
    ⟨a ^ p.1.val * x 0 ^ p.2.val * x 1 ^ (m + r - p.1.val - p.2.val), by
      have h := mem p.1.val p.2.val (m + r - p.1.val - p.2.val)
      rw [show p.1.val + p.2.val + (m + r - p.1.val - p.2.val) = m + r by omega] at h
      exact h⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (V (m + r)).subtype
      (rectangle_independent a x r hx h0 (m + r) (m + 1))
  simpa using hli.fintype_card_le_finrank

theorem degree_le (V : ℕ → Submodule K E) [∀ n, FiniteDimensional K (V n)]
    (a : E) (x : Fin 2 → E) (r : ℕ) (hx : AlgebraicIndependent K x)
    (h0 : LinearIndependent (IntermediateField.adjoin K (Set.range x))
      (fun i : Fin r => a ^ i.val))
    (mem : ∀ i j k : ℕ, a ^ i * x 0 ^ j * x 1 ^ k ∈ V (i + j + k))
    (D c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = D * n + c) : (r : ℝ) ≤ D := by
  obtain ⟨N, hN⟩ := hilbert
  by_contra! hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) ((D * r + c) / ((r : ℝ) - D)))
  have hn : N ≤ m := by
    exact_mod_cast (le_max_left (N : ℝ) ((D * r + c) / ((r : ℝ) - D))).trans hm.le
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hgt)).mp
    ((le_max_right (N : ℝ) ((D * r + c) / ((r : ℝ) - D))).trans_lt hm)
  have hb : ((r * (m + 1) : ℕ) : ℝ) ≤ (Module.finrank K (V (m + r)) : ℝ) :=
    Nat.cast_le.mpr (rectangle_bound V a x r hx h0 mem m)
  rw [hN (m + r) (by omega)] at hb
  push_cast at hb
  linarith only [hb, hlarge, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem minpoly_degree_le (V : ℕ → Submodule K E) [∀ n, FiniteDimensional K (V n)]
    (a : E) (x : Fin 2 → E) (hx : AlgebraicIndependent K x)
    (mem : ∀ i j k : ℕ, a ^ i * x 0 ^ j * x 1 ^ k ∈ V (i + j + k))
    (D c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (V n) : ℝ) = D * n + c) :
    ((minpoly (IntermediateField.adjoin K (Set.range x)) a).natDegree : ℝ) ≤ D := by
  apply degree_le V a x _ hx _ mem D c hilbert
  exact linearIndependent_pow a

end Q476.GeomPencilBound
