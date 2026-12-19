import PositiveRETAffine
import PositiveRETSections
import PositiveResolveRETModelFull

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves

namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

theorem ret_normal_open {X : Scheme.{0}} [IsIntegral X]
    (hn : ∀ x : X, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x))
    (U : X.Opens) [QuasiCompact U.ι] (hd : DenseRange U.ι) : IntegralLLP U.ι := by
  choose V hV hx htop using fun x : X =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hv : iSup V = ⊤ := top_unique fun x _ => (le_iSup V x : V x ≤ _) (hx x)
  rw [IntegralLLP.iff_isIso]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    V hv ?_
  intro x
  haveI : Nonempty (V x) := ⟨⟨x, hx x⟩⟩
  haveI : IsAffine (V x).toScheme := hV x
  haveI : IsIntegral (V x).toScheme := isIntegral_of_isOpenImmersion (V x).ι
  haveI : IsIntegrallyClosed Γ((V x).toScheme, ⊤) := ret_sections (V x).ι hn
  let g := pullback.snd U.ι (V x).ι
  obtain ⟨u, hu⟩ := hd.exists_mem_open (V x).isOpen ⟨x, hx x⟩
  have hr : (⟨U.ι u, hu⟩ : (V x).toScheme) ∈ Set.range g := by
    rw [show g = pullback.snd U.ι (V x).ι from rfl, IsOpenImmersion.range_pullbackSnd]
    exact ⟨u, rfl⟩
  haveI : Nonempty g.opensRange := ⟨⟨_, hr⟩⟩
  have hg : IntegralLLP g := by
    have e := (IntegralLLP.of_isIso g.isoOpensRange.hom).comp (ret_affine g.opensRange)
    rwa [g.isoOpensRange_hom_ι] at e
  change IsIso (U.ι.fromNormalization ∣_ V x)
  rw [← (isPullback_morphismRestrict U.ι.fromNormalization (V x)).flip.isoPullback_hom_snd]
  haveI : IsIso (pullback.snd U.ι.fromNormalization (V x).ι) := by
    rw [← isIso_comp_left_iff (U.ι.normalizationPullback (V x).ι),
      Scheme.Hom.normalizationPullback_snd, ← IntegralLLP.iff_isIso]
    exact hg
  infer_instance

theorem ret_normal_smooth_open (X : SFT (Sp ℂ)) [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) :
    ∃ U : X.X.Opens, Smooth (U.ι ≫ X.π) ∧ DenseRange U.ι ∧ IntegralLLP U.ι := by
  haveI : AlgebraicGeometry.IsReduced X.X := by
    refine @isReduced_of_isReduced_stalk X.X fun x => ?_
    haveI : IsDomain (X.X.presheaf.stalk x) := (hn x).1
    infer_instance
  haveI : IsIntegral X.X := isIntegral_of_irreducibleSpace_of_isReduced X.X
  let U := X.π.smoothLocus
  have hd : DenseRange U.ι := by
    change Dense (Set.range U.ι)
    rw [U.range_ι]
    exact X.π.dense_smoothLocus_of_perfectField
  refine ⟨U, ?_, hd, ret_normal_open hn U hd⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique (fun x _ => x.property)

#print axioms ret_normal_smooth_open
end Positive
