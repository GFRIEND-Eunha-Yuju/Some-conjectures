import Mathlib

/-!
Section 3 over a field containing all characteristic roots.
Removing one linear factor from a split annihilator suffices for the
spanning argument, including repeated roots. For a vector in an invariant
subspace one can choose all its components in that same subspace.
-/

namespace Q472.Spectrum.Split

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On a different primary space, every vector has a preimage under
`A - a • 1` in the sum of the primary spaces. -/
private theorem lift_other (A : Module.End K V) (a b : K) (hba : b ≠ a)
    (n : ℕ) (x : V) (hx : ((A - b • 1) ^ n) x = 0) :
    x ∈ (⨆ c : K, A.maxGenEigenspace c).map (A - a • 1) := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]
    exact Submodule.zero_mem _
  | succ n ih =>
    have hxS : x ∈ ⨆ c : K, A.maxGenEigenspace c :=
      (le_iSup A.maxGenEigenspace b) ((A.mem_maxGenEigenspace b x).mpr ⟨n + 1, hx⟩)
    rw [pow_succ, Module.End.mul_apply] at hx
    have hdiff : (b - a) • x ∈ (⨆ c : K, A.maxGenEigenspace c).map (A - a • 1) := by
      have he : (b - a) • x = (A - a • 1) x - (A - b • 1) x := by
        change (b - a) • x = (A x - a • x) - (A x - b • x)
        rw [sub_smul]
        abel
      rw [he]
      exact ((⨆ c : K, A.maxGenEigenspace c).map (A - a • 1)).sub_mem
        ⟨x, hxS, rfl⟩ (ih _ hx)
    have h := ((⨆ c : K, A.maxGenEigenspace c).map (A - a • 1)).smul_mem
      (b - a)⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hba), one_smul] at h

private theorem remove_factor (A : Module.End K V) (a : K) (x : V)
    (hx : (A - a • 1) x ∈ ⨆ b : K, A.maxGenEigenspace b) :
    x ∈ ⨆ b : K, A.maxGenEigenspace b := by
  let S := ⨆ b : K, A.maxGenEigenspace b
  have hcover : S ≤ A.maxGenEigenspace a ⊔ S.map (A - a • 1) := by
    refine iSup_le fun b => ?_
    by_cases hba : b = a
    · subst b
      exact le_sup_left
    · refine le_trans ?_ le_sup_right
      intro v hv
      obtain ⟨n, hn⟩ := (A.mem_maxGenEigenspace b v).mp hv
      exact lift_other A a b hba n v hn
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp (hcover hx)
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  have he : (A - a • 1) (x - v) = u := by
    rw [map_sub, ← huw, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := (A.mem_maxGenEigenspace a u).mp hu
  have hxv : x - v ∈ A.maxGenEigenspace a := by
    refine (A.mem_maxGenEigenspace a _).mpr ⟨n + 1, ?_⟩
    rw [pow_succ, Module.End.mul_apply, he, hn]
  have h := S.add_mem ((le_iSup A.maxGenEigenspace a) hxv) hv
  rwa [sub_add_cancel] at h

/-- A product of linear factors annihilating a single vector suffices.
No dimension hypothesis enters this step. -/
theorem mem_span_of_split_annihilator (A : Module.End K V) (roots : Multiset K)
    (x : V) (hx : aeval A (roots.map (fun a => X - C a)).prod x = 0) :
    x ∈ ⨆ b : K, A.maxGenEigenspace b := by
  induction roots using Multiset.induction_on generalizing x with
  | empty =>
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]
    exact Submodule.zero_mem _
  | @cons a roots ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C a),
      map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one] at hx
    exact remove_factor A a x (ih _ hx)

theorem span_eq_top [FiniteDimensional K V] (A : Module.End K V)
    (hsplit : A.charpoly.Splits) :
    (⨆ a : K, A.maxGenEigenspace a) = ⊤ := by
  apply top_unique
  intro x _
  apply mem_span_of_split_annihilator A A.charpoly.roots x
  rw [← hsplit.eq_prod_roots_of_monic A.charpoly_monic, A.aeval_self_charpoly] <;> rfl

theorem hasEigenvalue_of_terminal (A : Module.End K V) (a : K) (x : V) (d : ℕ)
    (hlast : ((A - a • 1) ^ d) x ≠ 0)
    (hnext : ((A - a • 1) ^ (d + 1)) x = 0) : A.HasEigenvalue a := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ((A - a • 1) ^ d) x)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hlast⟩
  rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at hnext
  exact sub_eq_zero.mp hnext

theorem nonzero_of_terminal_on (A : Module.End K V) (P : Submodule K V)
    (hP : ∀ v ∈ P, A v ∈ P) (hinj : Set.InjOn A (P : Set V))
    (a : K) (x : V) (hx : x ∈ P) (d : ℕ)
    (hlast : ((A - a • 1) ^ d) x ≠ 0)
    (hnext : ((A - a • 1) ^ (d + 1)) x = 0) : a ≠ 0 := by
  rintro rfl
  simp only [zero_smul, sub_zero] at hlast hnext
  have hmem (n : ℕ) : (A ^ n) x ∈ P := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hP _ ih
  rw [pow_succ', Module.End.mul_apply] at hnext
  exact hlast (hinj (hmem d) P.zero_mem (hnext.trans (map_zero A).symm))

private theorem terminal (T : Module.End K V) (x : V) (n : ℕ) (hn : (T ^ n) x = 0) :
    ∃ d : ℕ, x ≠ 0 → (T ^ d) x ≠ 0 ∧ (T ^ (d + 1)) x = 0 := by
  induction n with
  | zero =>
    have hx : x = 0 := by simpa using hn
    exact ⟨0, fun h => (h hx).elim⟩
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · exact ih h
    · exact ⟨n, fun _ => ⟨h, hn⟩⟩

theorem primary_decomposition_invariant [FiniteDimensional K V]
    (A : Module.End K V) (x : V) (hsplit : A.charpoly.Splits)
    (P : Submodule K V) (hP : ∀ v ∈ P, A v ∈ P) (hx : x ∈ P) :
    ∃ (s : Finset K) (y : K → V) (d : K → ℕ),
      x = ∑ a ∈ s, y a ∧ ∀ a ∈ s, y a ∈ P ∧ y a ≠ 0 ∧
        ((A - a • 1) ^ d a) (y a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (y a) = 0 := by
  classical
  have hspan : (⨆ a : K, P ⊓ A.maxGenEigenspace a) = P :=
    (Submodule.eq_iSup_inf_genEigenspace (f := A) (p := P) ⊤ hP
      (span_eq_top A hsplit)).symm
  have hx' : x ∈ ⨆ a : K, P ⊓ A.maxGenEigenspace a := by rwa [hspan]
  obtain ⟨z, hz, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx'
  have hterm (a : K) : ∃ d : ℕ, z a ≠ 0 →
      ((A - a • 1) ^ d) (z a) ≠ 0 ∧ ((A - a • 1) ^ (d + 1)) (z a) = 0 := by
    obtain ⟨n, hn⟩ := (A.mem_maxGenEigenspace a (z a)).mp (hz a).2
    exact terminal _ _ n hn
  choose d hd using hterm
  refine ⟨z.support, (fun a => z a), d, ?_, ?_⟩
  · first | exact hsum.symm | exact hsum
  · intro a ha
    have hne := Finsupp.mem_support_iff.mp ha
    exact ⟨(hz a).1, hne, hd a hne⟩

theorem primary_decomposition [FiniteDimensional K V]
    (A : Module.End K V) (x : V) (hsplit : A.charpoly.Splits) :
    ∃ (s : Finset K) (y : K → V) (d : K → ℕ),
      x = ∑ a ∈ s, y a ∧ ∀ a ∈ s, y a ≠ 0 ∧
        ((A - a • 1) ^ d a) (y a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (y a) = 0 := by
  obtain ⟨s, y, d, hsum, hd⟩ :=
    primary_decomposition_invariant A x hsplit ⊤ (by simp) (by simp)
  exact ⟨s, y, d, hsum, fun a ha => (hd a ha).2⟩

theorem primary_decomposition_on_injective [FiniteDimensional K V]
    (A : Module.End K V) (x : V) (hsplit : A.charpoly.Splits)
    (P : Submodule K V) (hP : ∀ v ∈ P, A v ∈ P)
    (hinj : Set.InjOn A (P : Set V)) (hx : x ∈ P) :
    ∃ (s : Finset K) (y : K → V) (d : K → ℕ),
      x = ∑ a ∈ s, y a ∧ ∀ a ∈ s, a ≠ 0 ∧
        ((A - a • 1) ^ d a) (y a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (y a) = 0 := by
  obtain ⟨s, y, d, hsum, hd⟩ := primary_decomposition_invariant A x hsplit P hP hx
  refine ⟨s, y, d, hsum, ?_⟩
  intro a ha
  obtain ⟨hy, _, hlast, hnext⟩ := hd a ha
  exact ⟨nonzero_of_terminal_on A P hP hinj a (y a) hy (d a) hlast hnext, hlast, hnext⟩

end Q472.Spectrum.Split
