import TestKltGeometry44SNC

/-!
# Global functions on the reduced fibre after the SNC refinement

Work on the fibre over one point of the relative normalization. In particular
we do not assume that the point fibre is reduced, irreducible or smooth.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A T B : Scheme.{0}}

/-- Global functions are constants without any irreducibility assumption.
Each singly generated subalgebra has discrete spectrum by integrality, and
preconnected spectrum by dominance. Reducedness removes the nilpotents. -/
private theorem constants (f : X ⟶ Sp ℂ) [IsProper f] [ConnectedSpace X]
    [AlgebraicGeometry.IsReduced X] :
    Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom := by
  let F := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.germ ⊤ (Classical.arbitrary X) trivial).hom.domain_nontrivial
  have pc : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.toSpecΓ.denseRange.preconnectedSpace X.toSpecΓ.continuous
  let : Algebra ℂ Γ(X, ⊤) := F.hom.toAlgebra
  have : Algebra.IsIntegral ℂ Γ(X, ⊤) := ⟨hF⟩
  refine ⟨F.hom.injective,fun x ↦ ?_⟩
  let S := Algebra.adjoin ℂ ({x} : Set Γ(X, ⊤))
  have : Module.Finite ℂ S := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral x)
  have : IsArtinianRing S := IsArtinianRing.of_finite ℂ S
  have h : DenseRange (PrimeSpectrum.comap S.val.toRingHom) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
    exact bot_le
  have : PreconnectedSpace (PrimeSpectrum S) := h.preconnectedSpace
    (PrimeSpectrum.continuous_comap _)
  have : _root_.IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  have field : IsField S := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
    subsingleton_of_preconnected_totallyDisconnected
  let := field.toField
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := S)).2
    ⟨x,Algebra.subset_adjoin (mem_singleton x)⟩
  exact ⟨a,congrArg Subtype.val ha⟩

/-- The dense chart of a proper birational morphism is enough for the
connectedness theorem; one need not retain the old chart in a refinement. -/
private theorem modified_connected (ρ : T ⟶ Sp ℂ) [LocallyOfFiniteType ρ]
    (v : B ⟶ T) [IsProper v] [Smooth (v ≫ ρ)] [IsSeparated (v ≫ ρ)]
    (hv : Birat v) (hn : nnNormal T) (t : ρ.An s₀) :
    ConnectedSpace ↥(pullback v t.val.hom) := by
  have := Smooth.isReduced (v ≫ ρ)
  have := hv.surjective
  obtain ⟨U,j,hj,dj,hi,di⟩ := hv
  let i := j ≫ v
  have sm : Smooth (i ≫ ρ) := by unfold i; rw [Category.assoc]; infer_instance
  let w : v ≫ ρ = v ≫ ρ := rfl
  have inj : InjOn (v.an w) (v.an w ⁻¹' locus i ρ s₀) := by
    intro y hy z _ eq
    have sub : range (v.pt y.val).hom ⊆ isoLocus v := by
      rintro _ ⟨a,rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
      exact range_subset_isoLocus_of_dominant_section (i := j) (f := v) rfl hy
    apply Subtype.ext
    apply Scheme.pt.ext
    exact (existsUnique_lift_of_range_subset_isoLocus _ sub).unique rfl
      (congrArg Scheme.pt.hom (congrArg Subtype.val eq.symm))
  have dense : Dense (v.an w ⁻¹' locus i ρ s₀) := by
    refine ((v ≫ ρ).dense_anSupport_open s₀ j.isOpenEmbedding.isOpen_range j.denseRange).mono ?_
    rintro y ⟨u,hu⟩
    change (v.pt y.val).support ∈ range i
    rw [Scheme.pt.support_pt,← hu]
    exact ⟨u,rfl⟩
  have sur : Function.Surjective (v.an (s := s₀) w) := fun b ↦
    (v.mem_range_an w b).mpr (v.surjective _)
  let k := T.affineCover.f (T.affineCover.idx t.val.support)
  exact (FibreNerve.connected_fibre_iff v w t).mp
    (KltFibre.connected_over_chart sm i.denseRange (v.isProperMap_an w) sur inj dense k
      (Active.nnNormal_of_open k hn) t (T.affineCover.covers t.val.support))

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Applies to the modification `m` constructed by `collision_snc_hilbert`,
including at the collided point `t`. Both connectedness and the full ring of
functions are computed on the individual fibre, not on all branches over `x`. -/
theorem refined_fibre_sections (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] (m : B ⟶ A) [IsProjective m] (bm : Birat m) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let v := m ≫ g.toNormalization
    let ρ := g.fromNormalization ≫ π
    Smooth (v ≫ ρ) → ∀ t : ρ.An s₀,
      let F := pullback v t.val.hom
      let f := ι F ≫ pullback.snd v t.val.hom
      ConnectedSpace ↥F ∧ ConnectedSpace ↥(red F) ∧
        Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨fr,hn,_,hu,bu⟩ := detector_modification hp e
  have := IsProjective.isProper m
  have := IsProjective.isProper (e ≫ p).toNormalization
  have := IsQuasiProjective.isSeparated P.π
  intro g v ρ sm t F f
  have : IsSeparated (v ≫ ρ) := by
    unfold v ρ
    rw [Category.assoc,g.toNormalization_fromNormalization_assoc]
    unfold g
    rw [Category.assoc e,hp.over]
    infer_instance
  have conn : ConnectedSpace ↥F := modified_connected ρ v (bm.comp bu) hn t
  have cr : ConnectedSpace ↥(red F) := (ι F).isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp (by rw [range_ι]; exact isConnected_univ))
  exact ⟨conn,cr,constants f⟩

#print axioms refined_fibre_sections
end Positive.TheoremSix.KltDescent
