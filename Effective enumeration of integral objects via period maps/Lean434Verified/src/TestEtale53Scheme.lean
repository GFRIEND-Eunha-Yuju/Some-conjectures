import TestEtale53Affine
import ComponentHorizontal

/-! # Étaleness from two universally open maps

Both schemes may have several components. Restrict to normal integral
open affines on the target. In their inverse images each irreducible
component is open *and closed*, so restriction on the source preserves
finiteness as well as the two openness conditions.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
namespace Positive.TheoremSix.Etale53

private theorem split_source {X B : Scheme.{0}} (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    [IsAffine X] [AlgebraicGeometry.IsIntegral X] (hn : nnNormal X) (hb : nnNormal B)
    (f : B ⟶ X) [IsFinite f] (ho : UniversallyOpen f)
    (hd : UniversallyOpen (pullback.diagonal f)) : Etale f := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have cl (b : B) := Scheme.isClopen_component (X := B) (fun z ↦ (hb z).1)
    (irreducibleComponent_mem_irreducibleComponents b)
  let C (b : B) : B.Opens := ⟨irreducibleComponent b,(cl b).2⟩
  have cov : iSup C = ⊤ := by
    refine top_le_iff.mp fun b _ ↦ ?_
    exact (le_iSup C b : C b ≤ _) (show b ∈ C b from mem_irreducibleComponent)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) C cov
  intro b
  have : IsClosedImmersion (C b).ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι]; exact (cl b).1)
  have : IrreducibleSpace (C b).toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hc := Active.nnNormal_of_open (C b).ι hb
  have : AlgebraicGeometry.IsIntegral (C b).toScheme :=
    Scheme.isIntegral_of_domain fun z ↦ (hc z).1
  have : UniversallyOpen ((C b).ι ≫ f) := comp_mem (@UniversallyOpen) _ _ inferInstance ho
  exact affine_etale π hn hc ((C b).ι ≫ f)
    (comp_mem (MorphismProperty.diagonal (@UniversallyOpen)) _ _
      (inferInstanceAs (UniversallyOpen (pullback.diagonal (C b).ι))) hd)

/-- A finite map between normal complex schemes of finite type is étale
if both it and its relative diagonal are universally open. No surjectivity,
connectedness, flatness, reduced tensor product or covering data are assumed. -/
theorem etale_of_open_diagonal {X B : SchFT ℂ} (hn : nnNormal X.X) (hb : nnNormal B.X)
    (q : B ⟶ X) [IsFinite q.hom] (ho : UniversallyOpen q.hom)
    (hd : UniversallyOpen (pullback.diagonal q.hom)) : Etale q.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale)
  intro x
  have hc := Scheme.isClopen_component (X := X.X) (fun z ↦ (hn z).1)
    (irreducibleComponent_mem_irreducibleComponents x)
  let C : X.X.Opens := ⟨irreducibleComponent x,hc.2⟩
  obtain ⟨U,hU,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := C) (x := x) mem_irreducibleComponent
  have hIr : IsIrreducible (U : Set X.X) :=
    ⟨⟨x,hx⟩,isIrreducible_irreducibleComponent.2.open_subset U.2 hsub⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIr
  have : IsAffine U.toScheme := hU
  have hnU := Active.nnNormal_of_open U.ι hn
  have : AlgebraicGeometry.IsIntegral U.toScheme := Scheme.isIntegral_of_domain fun z ↦ (hnU z).1
  have sq := (isPullback_morphismRestrict q.hom U).flip
  exact ⟨U,hx,split_source (U.ι ≫ X.π) hnU (Active.nnNormal_of_open (q.hom ⁻¹ᵁ U).ι hb)
    (q.hom ∣_ U) (of_isPullback (P := @UniversallyOpen) sq ho)
    (of_isPullback (P := MorphismProperty.diagonal (@UniversallyOpen)) sq hd)⟩

#print axioms etale_of_open_diagonal
end Positive.TheoremSix.Etale53
