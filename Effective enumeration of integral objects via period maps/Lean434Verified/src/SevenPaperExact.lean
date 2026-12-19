import SevenJointNormal
import WholeNormalExtension
import ComponentHorizontal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # The geometric implications after Theorem 7.1

The two examples themselves are in `SevenExplicit` and `SevenJointNormal`.
Here we treat arbitrary bases in the last paragraph of §7. In particular,
finiteness is assumed only for fibres of a function on *rational points*
after composition, not for fibres of the scheme morphism. The arithmetic
application of Theorem 6.1 is separate.
-/

open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
namespace Q478.TheoremSeven
open private dvr_of_dim_one from SevenFull
open private iso_fromNormalization from WholeNormalExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4800

section Surface
variable {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}

/-- Over a perfect field a normal scheme is smooth in codimension at most one. -/
theorem smooth_normal_codim_one (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (hn : nnNormal X) (x : X) (hx : Order.coheight x ≤ 1) : π.SmoothAt x := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsDomain (X.Os x) := (hn x).1
  apply Scheme.Hom.smoothAt_iff_regular.mpr
  rcases hx.eq_or_lt with h | h
  · have : IsDiscreteValuationRing (X.Os x) := dvr_of_dim_one (hn x).2
      ((ringKrullDim_stalk_eq_coheight x).trans (by simp [h]))
    infer_instance
  · have : Ring.KrullDimLE 0 (X.Os x) := krullDimLE_of_coheight_le
      (by rw [Order.lt_one_iff.mp h]; exact bot_le)
    let : Field (X.Os x) := Ring.KrullDimLE.isField_of_isReduced.toField
    infer_instance

/-- No irreducibility or equidimensionality assumption on the normal surface.
The bound on the closed complement is in the form used for isolated singularities. -/
theorem isolated_of_normal_surface (π : X ⟶ Sp k) [LocallyOfFiniteType π] [QuasiCompact π]
    (hn : nnNormal X) (hd : topologicalKrullDim X ≤ 2) :
    (π.smoothLocus : Set X)ᶜ.Finite ∧ topologicalKrullDim ↥((π.smoothLocus : Set X)ᶜ) ≤ 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian X := {}
  have := LocallyOfFiniteType.jacobsonSpace π
  let S := (π.smoothLocus : Set X)ᶜ
  have hc : IsClosed S := π.smoothLocus.isOpen.isClosed_compl
  have hpt (x : X) (hx : x ∈ S) : IsClosed ({x} : Set X) := by
    apply isClosed_of_closure_subset
    intro y hy
    by_contra hne
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
      (fun h ↦ hne ((Scheme.le_iff_specializes.mp h).antisymm hxy).eq)
    have hy' : Order.coheight y ≤ 2 := WithBot.coe_le_coe.mp
      ((Scheme.coheight_le_dim y).trans (by simpa using hd))
    have hx' : Order.coheight x ≤ 1 :=
      (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
        ((Order.coheight_add_one_le hlt).trans hy')
    exact hx (Scheme.Hom.mem_smoothLocus.mpr (smooth_normal_codim_one π hn x hx').formal)
  have hf : S.Finite := by
    obtain ⟨C,hC,hcl,hir,he⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
    rw [he]
    apply hC.sUnion
    intro T hT
    obtain ⟨x,hx⟩ := QuasiSober.sober (hir T hT) (hcl T hT)
    have hxS : x ∈ S := by rw [he]; exact Set.mem_sUnion_of_mem hx.mem hT
    rw [← show closure ({x} : Set X) = T from hx, (hpt x hxS).closure_eq]
    exact Set.finite_singleton _
  have : JacobsonSpace S := JacobsonSpace.of_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
  have : Finite S := hf.to_subtype
  have := JacobsonSpace.discreteTopology (closedPoints S).toFinite
  exact ⟨hf, topologicalKrullDim_zero_of_discreteTopology S⟩
end Surface

section Fibres
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : SchFT k} {T : Type*}

/-- Test quasi-finiteness just on the fibres of a composite on geometric points.
The target is arbitrary; the period map need not be algebraic or even continuous. -/
theorem quasiFinite_of_finite_composite (f : Y ⟶ X) (period : X.ratPt → T)
    (hf : ∀ t, {y : Y.ratPt | period (f.pt y) = t}.Finite) : LocallyQuasiFinite f.hom := by
  apply f.hom.quasiFiniteLocus_eq_top_iff.mp
  apply top_unique
  intro w _
  by_contra hw
  obtain ⟨y,hy⟩ := SFT.exists_ratPt_mem (X := Y)
    (Z := (f.hom.quasiFiniteLocus : Set Y.X)ᶜ) ⟨w,hw⟩
    f.hom.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  let x := f.pt y
  let S : Set Y.X := f.hom ⁻¹' {x.val.support}
  have hc : IsClosed S := (SFT.ratPt_closed x).preimage f.hom.continuous
  let A := {z : Y.ratPt | period (f.pt z) = period x}
  have ha : A.Finite := hf _
  let F : Set Y.X := ⋃ z ∈ A, {z.val.support}
  have hF : IsClosed F := ha.isClosed_biUnion fun z _ ↦ SFT.ratPt_closed z
  have hsub : S ⊆ F := by
    intro v hv
    by_contra hv'
    obtain ⟨z,hz,hz'⟩ := SFT.exists_ratPt_mem (X := Y) (Z := S ∩ Fᶜ)
      ⟨v,hv,hv'⟩ (hc.isLocallyClosed.inter hF.isOpen_compl.isLocallyClosed)
    have e : f.pt z = x := by
      apply Subtype.ext
      apply Scheme.pt.rational_ext X.π (f.pt z).property x.property
      exact (Scheme.pt.support_pt f.hom z.val).trans hz
    exact hz' (Set.mem_iUnion₂.mpr ⟨z,congrArg period e,rfl⟩)
  have hfin : F.Finite := ha.biUnion fun _ _ ↦ Set.finite_singleton _
  have : Finite S := (hfin.subset hsub).to_subtype
  have := LocallyOfFiniteType.jacobsonSpace Y.π
  have : JacobsonSpace S := JacobsonSpace.of_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
  have := JacobsonSpace.discreteTopology (closedPoints S).toFinite
  apply hy
  apply Scheme.Hom.mem_quasiFiniteLocus.mpr
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  rw [← (f.hom.fiberHomeo _).isOpen_image]
  have eq : f.hom y.val.support = x.val.support := (Scheme.pt.support_pt f.hom y.val).symm
  have : DiscreteTopology (f.hom ⁻¹' {f.hom y.val.support}) := by rwa [eq]
  exact isOpen_discrete _

/-- In particular a proper resolution with this property is finite. -/
theorem finite_of_finite_composite (f : Y ⟶ X) [IsProper f.hom] (period : X.ratPt → T)
    (hf : ∀ t, {y : Y.ratPt | period (f.pt y) = t}.Finite) : IsFinite f.hom := by
  have := quasiFinite_of_finite_composite f period hf
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.hom
end Fibres

section Normal
variable {X Y : Scheme.{0}}

private theorem affine_normal_iso (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.IsReduced Y]
    [IsLocallyNoetherian X] [IsAffine X] [IsIntegral X] (hn : nnNormal X) (hb : Birat f) :
    IsIso f := by
  obtain ⟨Z,i,hi,hid,hj,hjd⟩ := hb
  let j := i ≫ f
  let U := j.opensRange
  have : Nonempty U := by
    obtain ⟨z⟩ := j.denseRange.nonempty
    exact ⟨j z,z,rfl⟩
  have := iso_fromNormalization hn U
  let k := j.isoOpensRange.inv ≫ i
  have w : U.ι = k ≫ f := by
    dsimp only [k]
    rw [Category.assoc]
    exact j.isoOpensRange_inv_comp.symm
  let g := U.ι.normalizationDesc k f w
  have : IsDominant (U.ι.toNormalization ≫ g) := by
    rw [show U.ι.toNormalization ≫ g = k from U.ι.toNormalization_normalizationDesc k f w]
    dsimp only [k]
    infer_instance
  have := IsDominant.of_comp U.ι.toNormalization g
  have : IsIso (g ≫ f) := by
    rw [show g ≫ f = U.ι.fromNormalization from U.ι.normalizationDesc_comp k f w]
    infer_instance
  have := IsClosedImmersion.of_comp g f
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  have : IsIso g := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr g.ker_eq_bot
  exact (isIso_comp_left_iff g f).mp inferInstance

/-- An open base change preserves both dense opens, including for reducible bases. -/
private theorem birat_restrict {f : Y ⟶ X} (hb : Scheme.BirationalOver f (𝟙 X))
    (U : X.Opens) : Birat (f ∣_ U) := by
  obtain ⟨a, ha⟩ := hb
  have : IsDominant a.source.ι := by
    rw [isDominant_iff, DenseRange, a.source.range_ι]; exact a.dense_source
  have : IsDominant a.target.ι := by
    rw [isDominant_iff, DenseRange, a.target.range_ι]; exact a.dense_target
  have eq : a.source.ι ≫ f = a.iso.hom ≫ a.target.ι := by
    symm
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using ha
  have : IsDominant (a.source.ι ≫ f) := by rw [eq]; infer_instance
  have : IsOpenImmersion (a.source.ι ≫ f) := by rw [eq]; infer_instance
  let V := f ⁻¹ᵁ U
  have sq := isPullback_morphismRestrict a.source.ι V
  have sq' := sq.paste_horiz (isPullback_morphismRestrict f U)
  exact ⟨_, a.source.ι ∣_ V, inferInstance, isDominant_fst_of_isPullback_open sq V.ι.isOpenMap,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq'.flip inferInstance,
    isDominant_fst_of_isPullback_open sq' U.ι.isOpenMap⟩

/-- Finite birational maps from reduced schemes to locally Noetherian normal
schemes are isomorphisms. Both dense opens are those of `BirationalOver`. -/
theorem iso_of_finite_birational_normal (f : Y ⟶ X) [IsFinite f]
    [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian X] (hn : nnNormal X)
    (hb : Scheme.BirationalOver f (𝟙 X)) : IsIso f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) (f := f)
  intro x
  have hc := Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1)
    (irreducibleComponent_mem_irreducibleComponents x)
  let C : X.Opens := ⟨irreducibleComponent x, hc.2⟩
  obtain ⟨U,hU,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := C) (x := x) mem_irreducibleComponent
  have hIr : IsIrreducible (U : Set X) :=
    ⟨⟨x,hx⟩, isIrreducible_irreducibleComponent.2.open_subset U.2 hsub⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIr
  have : IsAffine U.toScheme := hU
  have hnU := Active.nnNormal_of_open U.ι hn
  have : IsIntegral U.toScheme := Scheme.isIntegral_of_domain (fun z ↦ (hnU z).1)
  exact ⟨U,hx,affine_normal_iso (f ∣_ U) hnU (birat_restrict hb U)⟩
end Normal

/-- The normal-base conclusion of the final paragraph, with only reducedness
needed of the source instead of smoothness. -/
theorem iso_of_finite_composite_normal {k : Type} [Field k] [IsAlgClosed k]
    {X Y : SchFT k} (f : Y ⟶ X) [IsProper f.hom] [AlgebraicGeometry.IsReduced Y.X]
    (hn : nnNormal X.X) (hb : Scheme.BirationalOver f.hom (𝟙 X.X))
    {T : Type*} (period : X.ratPt → T)
    (hf : ∀ t, {y : Y.ratPt | period (f.pt y) = t}.Finite) : IsIso f.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := finite_of_finite_composite f period hf
  exact iso_of_finite_birational_normal f.hom hn hb

#print axioms smooth_normal_codim_one
#print axioms isolated_of_normal_surface
#print axioms quasiFinite_of_finite_composite
#print axioms finite_of_finite_composite
#print axioms iso_of_finite_birational_normal
#print axioms iso_of_finite_composite_normal
end Q478.TheoremSeven
