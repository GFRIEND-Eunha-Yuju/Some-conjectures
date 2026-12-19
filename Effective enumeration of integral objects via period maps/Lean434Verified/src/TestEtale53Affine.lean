import TestEtale53Trace
import WholeNormalExtension
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Finite maps of normal integral affines over the complex numbers

Openness gives dominance on each nonempty open component. Openness of
its diagonal gives a clopen in the spectrum of the tensor product, and
therefore a separability element and flatness by integral trace.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open OAI.NumberTheory.Transcendence
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
namespace Positive.TheoremSix.Etale53
open private normal_sections from WholeNormalExtension

private theorem spec_flat {R S : CommRingCat.{0}} (φ : R ⟶ S) [IsDomain R] [IsDomain S]
    [IsIntegrallyClosed R] [IsIntegrallyClosed S] [CharZero R]
    (hf : φ.hom.Finite) (hi : Function.Injective φ.hom)
    (ho : UniversallyOpen (pullback.diagonal (Spec.map φ))) :
    Flat (Spec.map φ) ∧ FormallyUnramified (Spec.map φ) := by
  algebraize [φ.hom]
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let F := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
  have hF : Function.Surjective F := fun x ↦ ⟨.mk _ _ _ x 1, by simp [F]⟩
  have op : UniversallyOpen (Spec.map (CommRingCat.ofHom F)) := by
    rwa [← cancel_right_of_respectsIso (P := @UniversallyOpen) _
      (pullbackSpecIso R S S).inv, ← diagonal_SpecMap R S]
  have oh : IsOpen (Set.range (PrimeSpectrum.comap F)) :=
    (Spec.map (CommRingCat.ofHom F)).isOpenMap.isOpen_range
  rw [range_comap_of_surjective _ _ hF] at oh
  obtain ⟨proj,unr⟩ := trace_diagonal (R := R) (S := S) oh
  rw [Flat.SpecMap_iff,HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
  exact ⟨inferInstanceAs (Module.Flat R S),unr⟩

variable {X Y : Scheme.{0}}

/-- No flatness or scheme-theoretic unramifiedness input. -/
theorem affine_etale (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    [IsAffine X] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (nx : nnNormal X) (ny : nnNormal Y) (f : Y ⟶ X) [IsFinite f] [UniversallyOpen f]
    (ho : UniversallyOpen (pullback.diagonal f)) : Etale f := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsDominant f := ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have := normal_sections nx
  have := normal_sections ny
  let ι : ℂ →+* Γ(X, ⊤) := (π.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have : CharZero Γ(X, ⊤) := charZero_of_injective_ringHom ι.injective
  have nat (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
      P f ↔ P (Spec.map f.appTop) := by
    rw [← P.cancel_right_of_respectsIso _ X.toSpecΓ, Scheme.toSpecΓ_naturality,
      P.cancel_left_of_respectsIso]
  have h := spec_flat f.appTop f.finite_appTop (f.app_injective ⊤)
    ((nat (MorphismProperty.diagonal (@UniversallyOpen))).mp ho)
  rw [Etale.iff_flat_and_formallyUnramified, nat (@Flat), nat (@FormallyUnramified)]
  exact ⟨h.1,h.2,inferInstance⟩

#print axioms affine_etale
end Positive.TheoremSix.Etale53
