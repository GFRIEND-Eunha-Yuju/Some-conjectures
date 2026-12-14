import Mathlib

/-!
Section 3. Taking a common power to remove torsion ratios preserves
the splitting field. The proof uses an invariant eigenspace over the
algebraic closure and descends the resulting characteristic root.
-/

namespace Q472.Spectrum.Power

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem closed_preimage [IsAlgClosed K] (A : Module.End K V) (M : ℕ)
    {a : K} (ha : (A ^ M).HasEigenvalue a) :
    ∃ b : K, A.HasEigenvalue b ∧ b ^ M = a := by
  have hstable : ∀ x ∈ (A ^ M).eigenspace a, A x ∈ (A ^ M).eigenspace a := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_smul]
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  obtain ⟨hxmem, hxne⟩ := Module.End.hasEigenvector_iff.mp hx
  letI : Nontrivial ((A ^ M).eigenspace a) :=
    ⟨⟨⟨x, hxmem⟩, 0, fun h => hxne (congrArg Subtype.val h)⟩⟩
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (A.restrict hstable)
  obtain ⟨y, hy⟩ := hb.exists_hasEigenvector
  have hyne : (y : V) ≠ 0 := fun h =>
    (Module.End.hasEigenvector_iff.mp hy).2 (Subtype.ext h)
  have hyv : A.HasEigenvector b (y : V) :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hy.apply_eq_smul), hyne⟩
  refine ⟨b, Module.End.hasEigenvalue_of_hasEigenvector hyv, ?_⟩
  have hzero : (b ^ M - a) • (y : V) = 0 := by
    rw [sub_smul, ← hyv.pow_apply M, Module.End.mem_eigenspace_iff.mp y.property, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hyne)

private theorem mapped_preimage (A : Module.End K V) (hsplit : A.charpoly.Splits)
    (M : ℕ) {a : AlgebraicClosure K}
    (ha : ((A ^ M).charpoly.map (algebraMap K (AlgebraicClosure K))).IsRoot a) :
    ∃ b : K, A.HasEigenvalue b ∧ algebraMap K (AlgebraicClosure K) (b ^ M) = a := by
  rw [← LinearMap.charpoly_baseChange, LinearMap.baseChange_pow,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ha
  obtain ⟨c, hc, hpow⟩ := closed_preimage (A.baseChange (AlgebraicClosure K)) M ha
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at hc
  obtain ⟨b, rfl⟩ := hsplit.mem_range_of_isRoot A.charpoly_monic.ne_zero hc
  refine ⟨b, ?_, by rw [map_pow, hpow]⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot]
  rw [Polynomial.IsRoot, Polynomial.eval_map_apply] at hc
  exact (algebraMap K (AlgebraicClosure K)).injective (hc.trans (map_zero _).symm)

/-- All characteristic roots of the powered action still lie in the original field. -/
theorem splits_pow (A : Module.End K V) (hsplit : A.charpoly.Splits) (M : ℕ) :
    (A ^ M).charpoly.Splits := by
  apply Polynomial.Splits.of_splits_map (algebraMap K (AlgebraicClosure K))
    (IsAlgClosed.splits _)
  intro a ha
  obtain ⟨b, _, hb⟩ := mapped_preimage A hsplit M (Polynomial.isRoot_of_mem_roots ha)
  exact ⟨b ^ M, hb⟩

/-- Every eigenvalue of the power comes from an eigenvalue of the original action. -/
theorem eigenvalue_pow_preimage (A : Module.End K V) (hsplit : A.charpoly.Splits) (M : ℕ)
    {a : K} (ha : (A ^ M).HasEigenvalue a) : ∃ b : K, A.HasEigenvalue b ∧ b ^ M = a := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot] at ha
  have hmap : ((A ^ M).charpoly.map (algebraMap K (AlgebraicClosure K))).IsRoot
      (algebraMap K (AlgebraicClosure K) a) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_apply, ha, map_zero]
  obtain ⟨b, hb, hpow⟩ := mapped_preimage A hsplit M hmap
  exact ⟨b, hb, (algebraMap K (AlgebraicClosure K)).injective hpow⟩

theorem root_pow (A : Module.End K V) (hsplit : A.charpoly.Splits) (M : ℕ)
    {a : K} (ha : (A ^ M).HasEigenvalue a) : ∃ b : K, b ^ M = a := by
  obtain ⟨b, _, hb⟩ := eigenvalue_pow_preimage A hsplit M ha
  exact ⟨b, hb⟩

end Q472.Spectrum.Power
