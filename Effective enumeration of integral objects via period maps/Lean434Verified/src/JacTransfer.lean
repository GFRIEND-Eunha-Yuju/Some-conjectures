import Mathlib

namespace Bridge434.Jac

open MvPolynomial

/-- Specialize a common zero through a maximal ideal containing the
evaluation kernel. Only the set of variables needs to be finite. -/
theorem transfer_common_zero {k F : Type*} (Ω : Type*) [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [IsAlgClosed Ω] {ι σ : Type*} [Finite σ]
    (p : ι → MvPolynomial σ k) (h : ∃ x : σ → F, ∀ i, aeval x (p i) = 0) :
    ∃ y : σ → Ω, ∀ i, aeval y (p i) = 0 := by
  classical
  letI := Fintype.ofFinite σ
  obtain ⟨x, hx⟩ := h
  let ev : MvPolynomial σ k →ₐ[k] F := aeval x
  have hp : RingHom.ker ev ≠ ⊤ := by
    intro he
    have ho : (1 : MvPolynomial σ k) ∈ RingHom.ker ev := by simp [he]
    have hz : ev 1 = 0 := ho
    exact one_ne_zero ((map_one ev).symm.trans hz)
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal (RingHom.ker ev) hp
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  let q : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k ⧸ m) := Ideal.Quotient.mkₐ k m
  letI : Algebra.FiniteType k (MvPolynomial σ k ⧸ m) :=
    Algebra.FiniteType.of_surjective q Ideal.Quotient.mk_surjective
  letI : FiniteDimensional k (MvPolynomial σ k ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k (MvPolynomial σ k ⧸ m)
  let φ : (MvPolynomial σ k ⧸ m) →ₐ[k] Ω := IsAlgClosed.lift
  let y : σ → Ω := fun j => (φ.comp q) (X j)
  have heval : aeval y = φ.comp q := by
    ext j
    simp only [aeval_X, y]
  refine ⟨y, fun i => ?_⟩
  have hz : q (p i) = 0 := by
    change Ideal.Quotient.mk m (p i) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (show p i ∈ RingHom.ker ev from hx i))
  rw [heval, AlgHom.comp_apply, hz, map_zero]

end Bridge434.Jac
