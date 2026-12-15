import PositiveSmoothTest
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open Bridge434.Jac MvPolynomial

namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}

private theorem smooth_cancel_scalar {A B : Type} [CommRing A] [CommRing B]
    (e : k ≃+* A) (f : A →+* B) (h : (f.comp e.toRingHom).Smooth) : f.Smooth := by
  have he : e.symm.toRingHom.Smooth := RingHom.Smooth.of_bijective e.symm.bijective
  have eq : (f.comp e.toRingHom).comp e.symm.toRingHom = f := by
    ext a
    simp
  exact eq ▸ he.comp h

theorem smooth_patch_app (P : Patch π)
    (h : Algebra.FormallySmooth k (MvPolynomial (Fin P.n) k ⧸ P.ideal)) :
    (π.appLE ⊤ P.U (fun _ _ => trivial)).hom.Smooth := by
  letI : Algebra k Γ(X, P.U) := (scalar π P.U).toAlgebra
  let f : MvPolynomial (Fin P.n) k →ₐ[k] Γ(X, P.U) := aeval P.sections
  have hf : Function.Surjective f := P.substitution_surjective
  letI : Algebra.FiniteType k Γ(X, P.U) := Algebra.FiniteType.of_surjective f hf
  have hp : Algebra.FinitePresentation k Γ(X, P.U) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.FormallySmooth k (MvPolynomial (Fin P.n) k ⧸ RingHom.ker f) := h
  have hs : Algebra.FormallySmooth k Γ(X, P.U) :=
    Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hf)
  apply smooth_cancel_scalar (k := k) Sp.global
  change (algebraMap k Γ(X, P.U)).Smooth
  exact RingHom.smooth_algebraMap.mpr ⟨hs,hp⟩

theorem smooth_patch_of_test [NumberField k] [AlgebraicGeometry.IsReduced X]
    {P : Patch π} {α : k} {c : Coeff} {q : EqPatch}
    (hc : c.Represents α) (hq : q.Encodes α P) (ht : SmoothPatchTest α c q) :
    Algebra.FormallySmooth k (MvPolynomial (Fin P.n) k ⧸ P.ideal) := by
  have he := radical_eq_patch_ideal (Ω := AlgebraicClosure k) P (specSupport P c q α)
    (specSupport_iff hc hq)
  rw [← he]
  unfold SmoothPatchTest at ht
  rw [hq.1] at ht
  exact ht

theorem smooth_of_test [NumberField k] [AlgebraicGeometry.IsReduced X]
    {e : ProjectiveEmbedding π} {α : k} {c : Coeff} {q : EqProjective}
    (hc : c.Represents α) (hq : q.Encodes α e) (ht : SmoothTest α c q) : Smooth π := by
  let U : Fin e.n → X.affineOpens := fun i => ⟨(e.patch i).U, (e.patch i).aff⟩
  have cover : (⨆ i, (U i).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨P,hP,hx⟩ := e.patches_cover x
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
    exact (le_iSup (fun j => (U j).1) i) hx
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (f := π) U cover ?_
  intro i
  apply smooth_patch_app (e.patch i)
  exact smooth_patch_of_test hc (hq.chart i) (ht ⟨i.val, by rw [hq.1]; exact i.isLt⟩)

#print axioms smooth_of_test
end
end Positive
