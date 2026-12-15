import PositiveSmoothBridge

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open Bridge434.Jac MvPolynomial

namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}

theorem smooth_patch_quotient (P : Patch π) (h : Smooth π) :
    Algebra.FormallySmooth k (MvPolynomial (Fin P.n) k ⧸ P.ideal) := by
  have ha : (π.appLE ⊤ P.U (fun _ _ => trivial)).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) (f := π) h
      ⟨⊤, isAffineOpen_top _⟩ ⟨P.U, P.aff⟩ (fun _ _ => trivial)
  letI : Algebra k Γ(X, P.U) := (scalar π P.U).toAlgebra
  have he : (Sp.global : k ≃+* Γ(Sp k, ⊤)).toRingHom.Smooth :=
    RingHom.Smooth.of_bijective Sp.global.bijective
  have hs : (algebraMap k Γ(X, P.U)).Smooth := he.comp ha
  have : Algebra.FormallySmooth k Γ(X, P.U) :=
    RingHom.formallySmooth_algebraMap.mp hs.formallySmooth
  let f : MvPolynomial (Fin P.n) k →ₐ[k] Γ(X, P.U) := aeval P.sections
  have hf : Function.Surjective f := P.substitution_surjective
  exact Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hf).symm

theorem smooth_patch_test_of_smooth [NumberField k] [AlgebraicGeometry.IsReduced X]
    {P : Patch π} {α : k} {c : Coeff} {q : EqPatch}
    (hc : c.Represents α) (hq : q.Encodes α P) (h : Smooth π) :
    SmoothPatchTest α c q := by
  have he := radical_eq_patch_ideal (Ω := AlgebraicClosure k) P (specSupport P c q α)
    (specSupport_iff hc hq)
  have ht := smooth_patch_quotient P h
  rw [← he] at ht
  unfold SmoothPatchTest
  rw [hq.1]
  exact ht

theorem smooth_test_of_smooth [NumberField k] [AlgebraicGeometry.IsReduced X]
    {e : ProjectiveEmbedding π} {α : k} {c : Coeff} {q : EqProjective}
    (hc : c.Represents α) (hq : q.Encodes α e) (h : Smooth π) : SmoothTest α c q := by
  intro i
  exact smooth_patch_test_of_smooth hc (hq.chart ⟨i.val, by rw [← hq.1]; exact i.isLt⟩) h

theorem smooth_test_iff [NumberField k] [AlgebraicGeometry.IsReduced X]
    {e : ProjectiveEmbedding π} {α : k} {c : Coeff} {q : EqProjective}
    (hc : c.Represents α) (hq : q.Encodes α e) : SmoothTest α c q ↔ Smooth π :=
  ⟨smooth_of_test hc hq, smooth_test_of_smooth hc hq⟩

#print axioms smooth_test_of_smooth
#print axioms smooth_test_iff
end
end Positive
