import Q476.AlgoLocalCharts
import Q476.GeomCoefficientDescent

/-! Coefficient descent at geometric points. The chosen projection need not
commute with evaluation at the point. Instead, the original polynomial is a
finite linear combination of the base changes of its projections. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial GeomCoefficientDescent

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

theorem project_mul_map (T : L →ₗ[K] K) (u : MvPolynomial σ L)
    (v : MvPolynomial σ K) :
    project T (u * MvPolynomial.map (algebraMap K L) v) = project T u * v := by
  classical
  ext d
  rw [coeff_project, coeff_mul, map_sum, coeff_mul]
  exact Finset.sum_congr rfl fun e _ => by
    rw [coeff_map, coeff_project, project_mul_right]

private theorem project_sub (T : L →ₗ[K] K) (u v : MvPolynomial σ L) :
    project T (u - v) = project T u - project T v := by
  ext d
  simp only [coeff_project, coeff_sub, map_sub]

private theorem project_add (T : L →ₗ[K] K) (u v : MvPolynomial σ L) :
    project T (u + v) = project T u + project T v := by
  apply sub_eq_iff_eq_add.mp
  rw [← project_sub, add_sub_cancel_right]

/-- Membership in the extended ideal descends under every coefficient
functional. The induction allows arbitrary polynomial multipliers. -/
theorem project_mem_map (I : Ideal (MvPolynomial σ K)) (T : L →ₗ[K] K)
    (u : MvPolynomial σ L) (hu : u ∈ I.map (MvPolynomial.map (algebraMap K L))) :
    project T u ∈ I := by
  have step : ∀ z ∈ Submodule.span (MvPolynomial σ L)
      (MvPolynomial.map (algebraMap K L) '' (I : Set (MvPolynomial σ K))),
      ∀ r : MvPolynomial σ L, project T (r * z) ∈ I := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      intro r
      rw [project_mul_map]
      exact I.mul_mem_left _ hv
    | zero =>
      intro r
      have hz : project T (0 : MvPolynomial σ L) = 0 := by
        ext d
        simp [coeff_project]
      rw [mul_zero, hz]
      exact I.zero_mem
    | add z w _ _ h k =>
      intro r
      rw [mul_add, project_add]
      exact I.add_mem (h r) (k r)
    | smul a z _ h =>
      intro r
      rw [smul_eq_mul, ← mul_assoc]
      exact h (r * a)
  simpa only [one_mul] using step u hu 1

/-- A finite sum even for an infinite extension. -/
theorem project_reconstruct {ι : Type*} (b : Module.Basis ι K L) (u : MvPolynomial σ L) :
    ∃ s : Finset ι, (∑ i ∈ s, MvPolynomial.C (b i) *
      MvPolynomial.map (algebraMap K L) (project (b.coord i) u)) = u := by
  classical
  let s := u.support.biUnion fun d => (b.repr (u.coeff d)).support
  refine ⟨s, ?_⟩
  ext d
  have sub : (b.repr (u.coeff d)).support ⊆ s := by
    intro i hi
    by_cases hd : d ∈ u.support
    · exact Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
    · simp [notMem_support_iff.mp hd] at hi
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_project, Module.Basis.coord_apply]
  calc
    _ = ∑ i ∈ s, (b.repr (u.coeff d)) i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, mul_comm]
    _ = ∑ i ∈ (b.repr (u.coeff d)).support, (b.repr (u.coeff d)) i • b i := by
      symm
      apply Finset.sum_subset sub
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    _ = u.coeff d := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        b.linearCombination_repr (u.coeff d)

theorem exists_project_outside (K : Type*) [Field K] [Algebra K L]
    (P : Ideal (MvPolynomial σ L)) (u : MvPolynomial σ L) (hu : u ∉ P) :
    ∃ T : L →ₗ[K] K, MvPolynomial.map (algebraMap K L) (project T u) ∉ P := by
  classical
  let b := Module.Free.chooseBasis K L
  obtain ⟨s, hs⟩ := project_reconstruct b u
  by_contra! h
  apply hu
  rw [← hs]
  exact P.sum_mem fun i _ => P.mul_mem_left _ (h (b.coord i))

variable {d : ℕ}

theorem descend_u (E : Set (MvPolynomial (Fin d) K)) (F : Fin d → MvPolynomial (Fin d) K)
    (x : Fin d → L) (j : Fin d) (u : MvPolynomial (Fin d) L) (hu : eval x u ≠ 0)
    (hm : ∀ i, u * MvPolynomial.map (algebraMap K L) (F i) ∈
      (Ideal.span (insert (F j) E)).map (MvPolynomial.map (algebraMap K L))) :
    ∃ v : MvPolynomial (Fin d) K, eval x (MvPolynomial.map (algebraMap K L) v) ≠ 0 ∧
      ∀ i, v * F i ∈ Ideal.span (insert (F j) E) := by
  obtain ⟨T, hT⟩ := exists_project_outside K (RingHom.ker (eval x)) u hu
  refine ⟨project T u, hT, ?_⟩
  intro i
  rw [← project_mul_map]
  exact project_mem_map _ _ _ (hm i)

variable {R : Type*} [CommRing R]

theorem descend_chart (I : Ideal (MvPolynomial (Fin d) K))
    (π : MvPolynomial (Fin d) L →+* R)
    (ker : RingHom.ker π = I.map (MvPolynomial.map (algebraMap K L)))
    (F : Fin d → MvPolynomial (Fin d) K) (G : Fin d → MvPolynomial (Fin d) L)
    {n : ℕ} (degree : ∀ i, (G i).IsHomogeneous n)
    (cross : Cross (π ∘ MvPolynomial.map (algebraMap K L) ∘ F) (π ∘ G))
    (p : Ideal R) (j : Fin d) (nonzero : π (G j) ∉ p) :
    ∃ H : Fin d → MvPolynomial (Fin d) K, (∀ i, (H i).IsHomogeneous n) ∧
      Cross (π ∘ MvPolynomial.map (algebraMap K L) ∘ F)
        (π ∘ MvPolynomial.map (algebraMap K L) ∘ H) ∧
      π (MvPolynomial.map (algebraMap K L) (H j)) ∉ p := by
  obtain ⟨T, hT⟩ := exists_project_outside K (p.comap π) (G j) nonzero
  refine ⟨fun i => project T (G i), ?_, ?_, hT⟩
  · intro i e he
    exact degree i (mem_support_iff.mp
      (support_project_subset T (G i) (mem_support_iff.mpr he)))
  · intro i k
    have rel : G i * MvPolynomial.map (algebraMap K L) (F k) -
        G k * MvPolynomial.map (algebraMap K L) (F i) ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact cross i k
    rw [ker] at rel
    have proj := project_mem_map I T _ rel
    rw [project_sub, project_mul_map, project_mul_map] at proj
    have back := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K L)) proj
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, map_mul,
      map_sub, map_mul, map_mul, sub_eq_zero] at back
    exact back

end Q476.Algo.LocalCharts
