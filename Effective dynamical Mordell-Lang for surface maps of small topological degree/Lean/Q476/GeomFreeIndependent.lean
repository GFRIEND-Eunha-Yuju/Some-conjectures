import Mathlib
import Q476.GeomPivotBasis

/-!
# Q476. Separating relations by the three block degrees

A monomial in the scaled coordinate functions is supported at a single
exponent in the three marker variables. Projecting onto that exponent
converts a linear relation into a relation in the same graded piece.
-/

namespace Q476.GeomFreeIndependent

open MvPolynomial GeomPivotBasis

variable {σ Γ E : Type*} [Field E]

/-- Renaming the variables by their blocks adds the exponents in each block. -/
theorem marked_monomial (block : σ → Fin 3) (f : σ → E) (d : σ →₀ ℕ) :
    (d.prod fun i n => (C (f i) * X (block i)) ^ n) =
      monomial (d.mapDomain block) (d.prod fun i n => f i ^ n) := by
  rw [← rename_monomial, monomial_eq, map_mul, rename_C]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, rename_X]

variable (K : Type*) [Field K] [Algebra K E]

/-- Project onto a single marker monomial, retaining its coefficient in E. -/
noncomputable def projection (d : Fin 3 →₀ ℕ) :
    MvPolynomial (Fin 3) E →ₗ[K] MvPolynomial (Fin 3) E :=
  ((monomial d).comp (lcoeff E d)).restrictScalars K

/-- The marker exponent only needs to determine the degree. No nonzero
assumption on the original coordinate functions is necessary. -/
theorem indep_of_marker (m : MonomialOrder σ) (deg : (σ →₀ ℕ) → Γ)
    (v : (σ →₀ ℕ) → MvPolynomial (Fin 3) E) (marker : (σ →₀ ℕ) → (Fin 3 →₀ ℕ))
    (hdeg : ∀ a b, marker a = marker b → deg a = deg b)
    (hmon : ∀ e, ∃ r : E, v e = monomial (marker e) r) :
    LinearIndepOn K v {e | standard K m.toSyn deg v e} := by
  classical
  have project (a b : σ →₀ ℕ) :
      projection K (marker b) (v a) = if marker a = marker b then v a else 0 := by
    obtain ⟨r, hr⟩ := hmon a
    change monomial (marker b) ((v a).coeff (marker b)) = _
    rw [hr, coeff_monomial]
    by_cases hab : marker a = marker b
    · simp [hab]
    · simp [hab]
  refine (standard_linearIndepOn K m.toSyn (fun _ : σ →₀ ℕ => ()) v ()
    m.toSyn.injective).mono ?_
  intro e he
  change standard K m.toSyn deg v e at he
  refine ⟨rfl, ?_⟩
  change standard K m.toSyn (fun _ : σ →₀ ℕ => ()) v e
  intro h
  have hle :
      Submodule.span K (v '' {a | () = () ∧ m.toSyn a < m.toSyn e}) ≤
        (Submodule.span K (v '' {a | deg a = deg e ∧ m.toSyn a < m.toSyn e})).comap
          (projection K (marker e)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ⟨_, hlt⟩, rfl⟩
    apply Submodule.mem_comap.mpr
    rw [project]
    by_cases ha : marker a = marker e
    · rw [if_pos ha]
      exact Submodule.subset_span ⟨a, ⟨hdeg a e ha, hlt⟩, rfl⟩
    · rw [if_neg ha]
      exact Submodule.zero_mem _
  have hprojected := Submodule.mem_comap.mp (hle h)
  rw [project, if_pos rfl] at hprojected
  exact he hprojected

theorem indep_standard (m : MonomialOrder σ) (deg : (σ →₀ ℕ) → Γ)
    (v : (σ →₀ ℕ) → MvPolynomial (Fin 3) E) (key : Γ → (Fin 3 →₀ ℕ))
    (hkey : Function.Injective key)
    (hmon : ∀ e, ∃ a : E, v e = monomial (key (deg e)) a) :
    LinearIndepOn K v {e | standard K m.toSyn deg v e} :=
  indep_of_marker K m deg v (fun e => key (deg e)) (fun _ _ h => hkey h) hmon

/-- Independence for the monomials of the graph, with any compatible encoding
of the multidegree. -/
theorem indep_marked_of_degree (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E)
    (deg : (σ →₀ ℕ) → Γ)
    (hdeg : ∀ a b : σ →₀ ℕ, a.mapDomain block = b.mapDomain block → deg a = deg b) :
    LinearIndepOn K
      (fun d : σ →₀ ℕ => d.prod fun i n => (C (f i) * X (block i)) ^ n)
      {e | standard K m.toSyn deg
        (fun d : σ →₀ ℕ => d.prod fun i n => (C (f i) * X (block i)) ^ n) e} :=
  indep_of_marker K m deg _ (fun d => d.mapDomain block) hdeg
    (fun d => ⟨_, marked_monomial block f d⟩)

/-- The multidegree recorded directly by the three marker exponents. -/
theorem indep_marked (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E) :
    LinearIndepOn K
      (fun d : σ →₀ ℕ => d.prod fun i n => (C (f i) * X (block i)) ^ n)
      {e | standard K m.toSyn (fun d : σ →₀ ℕ => d.mapDomain block)
        (fun d : σ →₀ ℕ => d.prod fun i n => (C (f i) * X (block i)) ^ n) e} :=
  indep_marked_of_degree K m block f (fun d => d.mapDomain block) (fun _ _ h => h)

end Q476.GeomFreeIndependent
