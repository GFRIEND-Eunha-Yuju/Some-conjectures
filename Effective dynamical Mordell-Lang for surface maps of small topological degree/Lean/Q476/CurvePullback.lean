import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
import Mathlib.Algebra.Module.Submodule.Equiv

/-! A function-field automorphism transports a divisor by sending each valuation
ring to its image. Its restriction to bounded functions is a linear equivalence.
When the divisor class is fixed, a generator of the difference of divisors
corrects the automorphism to preserve the original space of functions. -/

namespace Q476.CurvePullback

open AlgebraicCurve AlgebraicCurve.SemilinearAut

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (σ : F ≃ₐ[K] F) (D : Divisor K F)

noncomputable def valuationRingEquiv (v : Place K F) :
    v.toValuationSubring ≃+* (ofAlgAut σ • v).toValuationSubring :=
  smulValuationSubringEquiv (ofAlgAut σ) v.toValuationSubring

@[simp] theorem valuationRingEquiv_apply (v : Place K F) (x : v.toValuationSubring) :
    (valuationRingEquiv σ v x : F) = σ (x : F) := rfl

theorem ord_image (v : Place K F) (f : F) :
    (ofAlgAut σ • v).ord (σ f) = v.ord f :=
  ord_smul (ofAlgAut σ) v f

theorem ord_apply (v : Place K F) (f : F) :
    v.ord (σ f) = ((ofAlgAut σ)⁻¹ • v).ord f := by
  have h := ord_image σ ((ofAlgAut σ)⁻¹ • v) f
  rwa [smul_inv_smul] at h

theorem degree_eq :
    Divisor.degree (ofAlgAut σ • D) = Divisor.degree D :=
  degree_smul (ofAlgAut σ) D

theorem transport_principal (f : F) (h : ∀ v : Place K F, D v = v.ord f)
    (w : Place K F) : (ofAlgAut σ • D) w = w.ord (σ f) := by
  rw [divisor_smul_apply, ord_apply, h]

theorem principal_iff : (ofAlgAut σ • D).IsPrincipal ↔ D.IsPrincipal := by
  constructor
  · intro h
    have h' := smul_mem_principal (ofAlgAut σ)⁻¹ (D := ofAlgAut σ • D) h
    rw [inv_smul_smul] at h'
    exact h'
  · intro h
    exact smul_mem_principal (ofAlgAut σ) (D := D) h

theorem mem_space_iff (f : F) :
    σ f ∈ LSpace (ofAlgAut σ • D) ↔ f ∈ LSpace D := by
  rw [mem_lSpace_iff_ord, mem_lSpace_iff_ord]
  refine or_congr ⟨fun h => σ.injective (h.trans (map_zero σ).symm),
    fun h => by rw [h, map_zero]⟩ ?_
  constructor
  · intro h v
    have hv := h (ofAlgAut σ • v)
    rwa [divisor_smul_apply_smul, ord_image] at hv
  · intro h w
    rw [divisor_smul_apply, ord_apply]
    exact h _

noncomputable def spaceEquiv : LSpace D ≃ₗ[K] LSpace (ofAlgAut σ • D) := by
  refine σ.toLinearEquiv.ofSubmodules _ _ ?_
  apply Submodule.ext
  intro y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_space_iff σ D x).mpr hx
  · intro hy
    refine ⟨σ.symm y, (mem_space_iff σ D (σ.symm y)).mp ?_, σ.apply_symm_apply y⟩
    rwa [σ.apply_symm_apply]

@[simp] theorem spaceEquiv_apply (x : LSpace D) :
    (spaceEquiv σ D x : F) = σ (x : F) := rfl

@[simp] theorem spaceEquiv_symm_apply (y : LSpace (ofAlgAut σ • D)) :
    ((spaceEquiv σ D).symm y : F) = σ.symm (y : F) := rfl

theorem ell_eq : ell (ofAlgAut σ • D) = ell D :=
  (spaceEquiv σ D).finrank_eq.symm

theorem exists_stable (hp : (ofAlgAut σ • D - D).IsPrincipal) :
    ∃ h : F, h ≠ 0 ∧ ∀ x ∈ LSpace D, h * σ x ∈ LSpace D := by
  obtain ⟨h, hne, hord⟩ := hp
  have hm : h ∈ LSpace (D - ofAlgAut σ • D) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    apply le_of_eq
    rw [← hord v, Finsupp.sub_apply, Finsupp.sub_apply, neg_sub]
  refine ⟨h, hne, fun x hx => ?_⟩
  have hmul := mul_mem_lSpace_add hm ((mem_space_iff σ D x).mpr hx)
  rwa [sub_add_cancel] at hmul

end Q476.CurvePullback
