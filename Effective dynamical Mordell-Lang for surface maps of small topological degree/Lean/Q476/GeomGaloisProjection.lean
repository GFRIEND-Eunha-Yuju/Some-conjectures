import Q476.GeomGaloisLinear
import Q476.AlgoChartDescent
import Q476.AlgoVectorTransfer
import Q476.GeomArithmeticBridge

/-! Descend equations valid on every conjugate of a geometric point.
Finite reconstruction of the coefficient family preserves the nonzero
test at that point, even when the coordinates are not rational. -/

namespace Q476.GeomGaloisProjection

open MvPolynomial GeomCoefficientDescent Algo

variable {K L ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosure K L] {n d : ℕ}

theorem eval_project_zero (T : L →ₗ[K] K) (p : MvPolynomial ι L)
    (x : ι → L) (h : ∀ σ : L ≃ₐ[K] L, eval (σ ∘ x) p = 0) :
    eval x (MvPolynomial.map (algebraMap K L) (project T p)) = 0 := by
  classical
  have vanishes (σ : L ≃ₐ[K] L) :
      ∑ a ∈ p.support, σ (p.coeff a) * a.prod (fun i e => x i ^ e) = 0 := by
    have eq := h σ.symm
    rw [MvPolynomial.eval_eq] at eq
    have mapped := congrArg σ eq
    simpa only [map_sum, map_mul, Finsupp.prod, map_prod, map_pow,
      Function.comp_apply, AlgEquiv.apply_symm_apply, map_zero] using mapped
  have hlin := GeomGaloisLinear.descend
    (fun a : ↥p.support => p.coeff a.val)
    (fun a : ↥p.support => a.val.prod (fun i e => x i ^ e)) T
    (fun σ => (Finset.sum_attach p.support
      (fun a => σ (p.coeff a) * a.prod (fun i e => x i ^ e))).trans (vanishes σ))
  rw [project, map_sum, map_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  exact (Finset.sum_attach p.support
    (fun a => algebraMap K L (T (p.coeff a)) * a.prod (fun i e => x i ^ e))).symm.trans hlin

omit [CharZero K] [IsAlgClosure K L] in
private theorem project_sub (T : L →ₗ[K] K) (p q : MvPolynomial ι L) :
    project T (p - q) = project T p - project T q := by
  ext a
  simp only [coeff_project, coeff_sub, map_sub]

theorem cross (T : L →ₗ[K] K) (p : GeomArithmeticBridge.Vector L d n)
    (x : VectorCert.Vars n d → L) (y : Fin d → L)
    (last : ∀ j, x (Sum.inr j) = y j) (q : ℕ)
    (h : ∀ σ : L ≃ₐ[K] L, ∀ i j,
      eval (σ ∘ x) (p i) * σ (y j) ^ q = eval (σ ∘ x) (p j) * σ (y i) ^ q) :
    ∀ i j,
      eval x (MvPolynomial.map (algebraMap K L) (project T (p i))) * y j ^ q =
      eval x (MvPolynomial.map (algebraMap K L) (project T (p j))) * y i ^ q := by
  intro i j
  let u (a : Fin d) : MvPolynomial (VectorCert.Vars n d) K := X (Sum.inr a) ^ q
  have rel := eval_project_zero T
    (p i * MvPolynomial.map (algebraMap K L) (u j) -
      p j * MvPolynomial.map (algebraMap K L) (u i)) x
    (fun σ => by
      simp only [u, map_sub, map_mul, map_pow, MvPolynomial.map_X, eval_X,
        Function.comp_apply, last, sub_eq_zero]
      exact h σ i j)
  rw [project_sub, LocalCharts.project_mul_map, LocalCharts.project_mul_map] at rel
  simpa only [u, map_sub, map_mul, map_pow, MvPolynomial.map_X, eval_X, last,
    sub_eq_zero] using rel

theorem family (K : Type*) [Field K] [CharZero K] [Algebra K L] [IsAlgClosure K L]
    {T : Type*} [Fintype T] (p : T → GeomArithmeticBridge.Vector L d n)
    (m e : ℕ) (c : Fin n → ℕ)
    (hd : ∀ t j, GeomLocal.HasDegrees (D := fun _ => Fin d) (p t j) m c) :
    ∃ (r : ℕ) (P : Fin r → GeomArithmeticBridge.Vector K d n),
      (∀ a j, GeomLocal.HasDegrees (D := fun _ => Fin d) (P a j) m c) ∧
      ∀ (t : T) (x : Fin n → Fin d → L) (y : Fin d → L),
        let z := GeomLocal.coordinates (D := fun _ : Fin n => Fin d) x y
        (fun j => eval z (p t j)) ≠ 0 →
        (∀ σ : L ≃ₐ[K] L, ∀ i j,
          eval (σ ∘ z) (p t i) * σ (y j) ^ (m * (e + 1)) =
          eval (σ ∘ z) (p t j) * σ (y i) ^ (m * (e + 1))) →
        ∃ i, VectorCert.WorksMv (fun j => MvPolynomial.map (algebraMap K L) (P i j))
          x y m e := by
  classical
  let b := Module.Free.chooseBasis K L
  choose s hs using fun t j => LocalCharts.project_reconstruct b (p t j)
  let S := Σ t : T, Σ j : Fin d, ↥(s t j)
  let a := Fintype.equivFin S
  let Q := fun (u : S) j => project (b.coord u.2.2.val) (p u.1 j)
  refine ⟨Fintype.card S, fun i => Q (a.symm i), ?_, ?_⟩
  · intro i j v hv
    exact hd (a.symm i).1 j v (support_project_subset _ _ hv)
  intro t x y z hn hc
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  change eval z (p t j) ≠ 0 at hj
  have survives : ∃ i ∈ s t j,
      eval z (MvPolynomial.map (algebraMap K L)
        (project (b.coord i) (p t j))) ≠ 0 := by
    by_contra! h
    apply hj
    rw [← hs t j, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_mul, h i hi, mul_zero]
  obtain ⟨i, hi, hne⟩ := survives
  let u : S := ⟨t,j,⟨i,hi⟩⟩
  refine ⟨a u, ?_⟩
  simp only [a.symm_apply_apply]
  refine ⟨fun l => eval z (MvPolynomial.map (algebraMap K L) (Q u l)),
    ?_, fun _ => rfl, cross (b.coord i) (p t) z y (fun _ => rfl) _ hc⟩
  exact fun heq => hne (congrFun heq j)

end Q476.GeomGaloisProjection
