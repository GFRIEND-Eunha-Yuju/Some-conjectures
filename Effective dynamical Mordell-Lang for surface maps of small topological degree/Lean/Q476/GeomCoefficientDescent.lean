import Mathlib

/-!
# Q476. Descent of polynomial certificate families to the ground field

At a rational point the cross equations are linear in the coefficients.
Only finitely many basis coordinates occur among these coefficients,
even when the extension field is an algebraic closure.
-/

namespace Q476.GeomCoefficientDescent

variable {K L σ J ι : Type*} [Field K] [Field L] [Algebra K L]

noncomputable def project (T : L →ₗ[K] K) (p : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (T (p.coeff d))

theorem coeff_project (T : L →ₗ[K] K) (p : MvPolynomial σ L) (d : σ →₀ ℕ) :
    (project T p).coeff d = T (p.coeff d) := by
  classical
  rw [project, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp [MvPolynomial.coeff_monomial]
  · intro e _ he
    simp [MvPolynomial.coeff_monomial, he]
  · intro hd
    simp [MvPolynomial.notMem_support_iff.mp hd]

theorem support_project_subset (T : L →ₗ[K] K) (p : MvPolynomial σ L) :
    (project T p).support ⊆ p.support := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_project] at hd
  by_contra h
  exact hd ((congrArg T (MvPolynomial.notMem_support_iff.mp h)).trans (map_zero T))

theorem project_mul_right (T : L →ₗ[K] K) (a : L) (b : K) :
    T (a * algebraMap K L b) = T a * b := by
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Evaluation commutes with projection at every ground-field point. -/
theorem eval_project (T : L →ₗ[K] K) (p : MvPolynomial σ L) (x : σ → K) :
    MvPolynomial.eval x (project T p) =
      T (MvPolynomial.eval (algebraMap K L ∘ x) p) := by
  rw [project, map_sum, MvPolynomial.eval_eq (algebraMap K L ∘ x) p, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, ← project_mul_right]
  simp only [Finsupp.prod, map_prod, map_pow, Function.comp_apply]

theorem cross_project (T : L →ₗ[K] K) (p : J → MvPolynomial σ L)
    (x : σ → K) (y : J → K) (q : ℕ)
    (hcross : ∀ i j,
      MvPolynomial.eval (algebraMap K L ∘ x) (p i) * algebraMap K L (y j) ^ q =
      MvPolynomial.eval (algebraMap K L ∘ x) (p j) * algebraMap K L (y i) ^ q) :
    ∀ i j, MvPolynomial.eval x (project T (p i)) * y j ^ q =
      MvPolynomial.eval x (project T (p j)) * y i ^ q := by
  intro i j
  rw [eval_project, eval_project, ← project_mul_right, ← project_mul_right,
    map_pow, map_pow, hcross i j]

/-- A single basis coordinate works for every component of the vector. -/
theorem exists_project_vector (b : Module.Basis ι K L) (p : J → MvPolynomial σ L)
    (x : σ → K) (y : J → K) (q : ℕ)
    (hF : (fun j => MvPolynomial.eval (algebraMap K L ∘ x) (p j)) ≠ 0)
    (hcross : ∀ i j,
      MvPolynomial.eval (algebraMap K L ∘ x) (p i) * algebraMap K L (y j) ^ q =
      MvPolynomial.eval (algebraMap K L ∘ x) (p j) * algebraMap K L (y i) ^ q) :
    ∃ k : ι, (fun j => MvPolynomial.eval x (project (b.coord k) (p j))) ≠ 0 ∧
      ∀ i j, MvPolynomial.eval x (project (b.coord k) (p i)) * y j ^ q =
        MvPolynomial.eval x (project (b.coord k) (p j)) * y i ^ q := by
  classical
  by_contra h
  apply hF
  funext j
  apply b.repr.injective
  rw [Pi.zero_apply, map_zero]
  apply Finsupp.ext
  intro k
  have hz : (fun i => MvPolynomial.eval x (project (b.coord k) (p i))) = 0 := by
    by_contra hn
    exact h ⟨k, hn, cross_project (b.coord k) p x y q hcross⟩
  have he := congrFun hz j
  simp only [eval_project, Module.Basis.coord_apply, Pi.zero_apply] at he
  exact he

/-- Index only the basis coordinates appearing in the original coefficients.
This is a finite family for an arbitrary extension of fields. -/
theorem project_family (K : Type*) [Field K] [Algebra K L]
    {T : Type*} [Finite T] [Fintype J] (p : T → J → MvPolynomial σ L) :
    ∃ (n : ℕ) (r : Fin n → J → MvPolynomial σ K),
      (∀ u, ∃ t, ∀ j, (r u j).support ⊆ (p t j).support) ∧
      ∀ (t : T) (x : σ → K) (y : J → K) (q : ℕ),
      (fun j => MvPolynomial.eval (algebraMap K L ∘ x) (p t j)) ≠ 0 →
      (∀ i j, MvPolynomial.eval (algebraMap K L ∘ x) (p t i) * algebraMap K L (y j) ^ q =
        MvPolynomial.eval (algebraMap K L ∘ x) (p t j) * algebraMap K L (y i) ^ q) →
      ∃ u, (fun j => MvPolynomial.eval x (r u j)) ≠ 0 ∧
        ∀ i j, MvPolynomial.eval x (r u i) * y j ^ q =
          MvPolynomial.eval x (r u j) * y i ^ q := by
  classical
  let _ := Fintype.ofFinite T
  let b := Module.Free.chooseBasis K L
  let S := Σ t : T, Σ j : J, Σ d : ↥((p t j).support),
    ↥((b.repr ((p t j).coeff d.val)).support)
  let e := Fintype.equivFin S
  let r := fun (s : S) j => project (b.coord s.2.2.2.val) (p s.1 j)
  refine ⟨Fintype.card S, fun u => r (e.symm u), ?_, ?_⟩
  · intro u
    exact ⟨(e.symm u).1, fun _ => support_project_subset _ _⟩
  intro t x y q hF hcross
  obtain ⟨k, hn, hc⟩ := exists_project_vector b (p t) x y q hF hcross
  have occurs : ∃ j, ∃ d ∈ (p t j).support,
      k ∈ (b.repr ((p t j).coeff d)).support := by
    by_contra! h
    apply hn
    funext j
    have hz : project (b.coord k) (p t j) = 0 := by
      unfold project
      apply Finset.sum_eq_zero
      intro d hd
      have hv : b.coord k ((p t j).coeff d) = 0 := by
        rw [Module.Basis.coord_apply]
        exact Finsupp.notMem_support_iff.mp (h j d hd)
      rw [hv, map_zero]
    simp only [hz, map_zero, Pi.zero_apply]
  obtain ⟨j, d, hd, hk⟩ := occurs
  let s : S := ⟨t, j, ⟨d, hd⟩, ⟨k, hk⟩⟩
  refine ⟨e s, ?_⟩
  simp only [e.symm_apply_apply]
  exact ⟨hn, hc⟩

end Q476.GeomCoefficientDescent
