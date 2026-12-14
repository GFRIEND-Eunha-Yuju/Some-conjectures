import Q476.AlgoNormalHeight
import Q476.AlgoOrbit
import Q476.GrowthPolynomial

/-! Upper height bounds on the actual domain of each partial iterate. -/

namespace Q476.Algo

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {d : ℕ}

theorem chart_normalHeight_bound (chart : Fin d → PolyExpr (Fin d) K) {n : ℕ}
    (hom : ∀ j, (chart j).toMv.IsHomogeneous n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : NormalPoint K d) (h : chartValue chart p.val ≠ 0),
      normalHeight (decode ⟨chartValue chart p.val, h⟩) ≤ A * (normalHeight p + 1) := by
  obtain ⟨A, hA, bound⟩ :=
    Growth.polynomial_chart_bound (p := fun j => (chart j).toMv) hom
  refine ⟨A, hA, ?_⟩
  intro p h
  have he : (fun j => MvPolynomial.eval p.val (chart j).toMv) = chartValue chart p.val :=
    funext (fun j => (PolyExpr.value_eq_eval (chart j) p.val).symm)
  have hn : (fun j => MvPolynomial.eval p.val (chart j).toMv) ≠ 0 :=
    fun hz => h (he.symm.trans hz)
  have upper := Growth.absoluteHeight_affine hA
    (bound (asProjective p) (Projectivization.mk K _ hn) p.val
      (normalPoint_ne_zero p) hn rfl rfl)
  rw [Growth.absoluteHeight_mk hn] at upper
  rw [normalHeight_decode, normalHeight_eq_absolute]
  rw [he] at upper
  exact upper

/-- A different common degree is allowed for each chart. -/
theorem projectiveStep_bound (charts : List (Fin d → PolyExpr (Fin d) K))
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p q, projectiveStep charts p = some q →
      normalHeight q ≤ A * (normalHeight p + 1) := by
  induction charts with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    intro p q h
    simp [projectiveStep, atlasStep, firstChart] at h
  | cons chart rest ih =>
    obtain ⟨n, hn⟩ := hom chart List.mem_cons_self
    obtain ⟨A, hA, head⟩ := chart_normalHeight_bound chart hn
    obtain ⟨B, _, tail⟩ := ih (fun c hc => hom c (List.mem_cons_of_mem _ hc))
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro p q h
    have hp : 0 ≤ normalHeight p + 1 := add_nonneg (normalHeight_nonneg p) zero_le_one
    rw [projectiveStep_cons] at h
    split at h
    · exact (tail p q h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    · rename_i hz
      rw [← Option.some.inj h]
      exact (head p hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

/-- Iterating the shifted height avoids expanding the composed polynomials. -/
theorem projectiveStep_iterate_bound (charts : List (Fin d → PolyExpr (Fin d) K))
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p q, partialIterate (projectiveStep charts) k p = some q →
      normalHeight q ≤ A * (normalHeight p + 1) := by
  obtain ⟨A, hA, bound⟩ := projectiveStep_bound charts hom
  have hbase : 1 ≤ A + 1 := hA.trans (le_add_of_nonneg_right zero_le_one)
  have shifted : ∀ m p q, partialIterate (projectiveStep charts) m p = some q →
      normalHeight q + 1 ≤ (A + 1) ^ m * (normalHeight p + 1) := by
    intro m
    induction m with
    | zero =>
      intro p q h
      change some p = some q at h
      rw [Option.some.inj h, pow_zero, one_mul]
    | succ m ih =>
      intro p q h
      obtain ⟨r, hr, last⟩ := partialIterate_prefix (projectiveStep charts) p q m 1 h
      rw [partialIterate_one] at last
      calc
        normalHeight q + 1 ≤ (A + 1) * (normalHeight r + 1) := by
          rw [add_mul, one_mul]
          exact add_le_add (bound r q last) (le_add_of_nonneg_left (normalHeight_nonneg r))
        _ ≤ (A + 1) * ((A + 1) ^ m * (normalHeight p + 1)) :=
          mul_le_mul_of_nonneg_left (ih p r hr) (zero_le_one.trans hbase)
        _ = (A + 1) ^ (m + 1) * (normalHeight p + 1) := by
          rw [pow_succ', mul_assoc]
  refine ⟨(A + 1) ^ k, one_le_pow₀ hbase, ?_⟩
  intro p q h
  exact (le_add_of_nonneg_right zero_le_one).trans (shifted k p q h)

theorem projectiveStep_upper (charts : List (Fin d → PolyExpr (Fin d) K))
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (x : ℕ → NormalPoint K d) (k : ℕ)
    (step : ∀ i, partialIterate (projectiveStep charts) k (x i) = some (x (i + 1))) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i, normalHeight (x (i + 1)) ≤ A * (normalHeight (x i) + 1) := by
  obtain ⟨A, hA, bound⟩ := projectiveStep_iterate_bound charts hom k
  exact ⟨A, hA, fun i => bound _ _ (step i)⟩

end Q476.Algo
