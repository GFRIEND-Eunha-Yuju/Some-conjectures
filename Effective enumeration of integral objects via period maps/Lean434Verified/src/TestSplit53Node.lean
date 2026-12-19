import TestSplit53

/-! # Certificates without isolated singularities on the node

A comparison to a smooth modification suffices: there is no need to transport
an SNC boundary through normalization, or to lift the action to the smooth model.
The dimension bound on the complex node is used separately in `extension_problem`. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52
open AtlasAction AtlasAction.ArithmeticStage HypothesisCut
variable {S Z X M : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  [NumberField K] [GroupoidLaws D] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]

section Comparison
variable {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] [IsAffineHom z]
  [AlgebraicGeometry.IsReduced Z] {σ : K →+* ℂ} {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [IsSFT π]
  {α : X ⟶ D.U} {A : AtlasAction D a z} {C : AtlasAction D α π}

/-- Dimension-free descent. Only the normal modification has to carry the
    action; its comparison with the smooth model need only exist over ℂ. -/
theorem certificate_of_comparison (e : z ≫ b = a ≫ D.p) (L : ArithmeticStage A)
    (hn : nnNormal L.X) (sz : IsPullback u π z (Sp.map σ))
    (hu : (C.compBase (Sp.map σ)).Equivariant A u)
    {p : M ⟶ X} [IsIso (p ∣_ π.smoothLocus)] [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)]
    (dp : Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M))
    {m : pullback L.p u ⟶ M} (hm : m ≫ p = pullback.snd L.p u)
    (sheet : HasTargetSheet C p) : HasAtlasCertificate D a z := by
  obtain ⟨V,W,f,hf,het,d,hd,c,ρ,E,hc,ec,H,hH,T,g,dom,hi,eg,target⟩ := sheet
  have sn := IsPullback.of_hasPullback L.p u
  have sc := sn.paste_vert sz
  have := IsProjective.isProper L.p
  have normal := nnNormal_fieldExtension sc hn
  have hf : LocallyOfFiniteType (pullback.snd L.p u) := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sn inferInstance
  have hq : QuasiCompact (pullback.snd L.p u) := MorphismProperty.of_isPullback
    (P := @QuasiCompact) sn inferInstance
  obtain ⟨iso,dense⟩ := modification_fibre sz sn L.dense
  obtain ⟨B,⟨hv,hb⟩,_⟩ := Equivariant.existsUnique_baseChange_map L.eqv sz sn hu
  refine ProjectiveModel.certificate e L.p L.B L.eqv z.smoothLocus A.smooth_saturated
    z.dense_smoothLocus_of_perfectField L.iso sc hv ?_
  rw [← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage,smoothLocus_field_pullback sz]
  exact Normal52.window_of_smooth normal dense hb dp hm f d E hc ec hH g hi eg target

/-- Apply scalar extension to a smooth modification dominated by a normal stage.
    This statement has no dimension condition and no boundary data. -/
theorem comparison_fibre (e : z ≫ b = a ≫ D.p) (L : ArithmeticStage A)
    (hn : nnNormal L.X) (sz : IsPullback u π z (Sp.map σ))
    (hu : (C.compBase (Sp.map σ)).Equivariant A u)
    {r : M ⟶ Z} [IsProjective r] [Surjective r] [IsIso (r ∣_ z.smoothLocus)] [Smooth (r ≫ z)]
    (dr : Dense ((r ⁻¹ᵁ z.smoothLocus : M.Opens) : Set M)) {k : L.X ⟶ M} (hk : k ≫ r = L.p) :
    let p := pullback.snd r u
    IsProjective p ∧ Surjective p ∧ IsIso (p ∣_ π.smoothLocus) ∧
      Dense ((p ⁻¹ᵁ π.smoothLocus : (pullback r u).Opens) : Set (pullback r u : Scheme.{0})) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧ (HasTargetSheet C p → HasAtlasCertificate D a z) := by
  have sr := IsPullback.of_hasPullback r u
  obtain ⟨ip,dp⟩ := modification_fibre sz sr dr
  have proj := MorphismProperty.of_isPullback (P := @IsProjective) sr (inferInstance : IsProjective r)
  have sur := MorphismProperty.of_isPullback (P := @Surjective) sr (inferInstance : Surjective r)
  have sm := MorphismProperty.of_isPullback (P := @Smooth) (sr.paste_vert sz)
    (inferInstance : Smooth (r ≫ z))
  have := IsProjective.isProper (pullback.snd r u)
  have qc : QuasiCompact (pullback.snd r u ≫ π) := by infer_instance
  have comm : (pullback.fst L.p u ≫ k) ≫ r = pullback.snd L.p u ≫ u := by
    rw [Category.assoc,hk,pullback.condition]
  let m := pullback.lift (pullback.fst L.p u ≫ k) (pullback.snd L.p u) comm
  have hm : m ≫ pullback.snd r u = pullback.snd L.p u := pullback.lift_snd ..
  exact ⟨proj,sur,ip,dp,sm,qc,certificate_of_comparison e L hn sz hu dp hm⟩

/-- Reduction to one smooth projective model over the original complex place. -/
theorem reduce_surface (e : z ≫ b = a ≫ D.p) (hd : topologicalKrullDim X ≤ 2)
    (sz : IsPullback u π z (Sp.map σ)) (hu : (C.compBase (Sp.map σ)).Equivariant A u) :
    ∃ (M : Scheme.{0}) (p : M ⟶ X), IsProjective p ∧ Surjective p ∧
      IsIso (p ∣_ π.smoothLocus) ∧ Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M) ∧
      Smooth (p ≫ π) ∧ QuasiCompact (p ≫ π) ∧
      (HasTargetSheet C p → HasAtlasCertificate D a z) := by
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sz.flip (field_fpqc σ).2.1
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sz.flip (field_fpqc σ).2.2
  obtain ⟨F,hF,h,res⟩ := arithmetic_surface A e ((dim_le_of_flat_surjective u).trans hd)
  let i := Sp.map (IntermediateField.inclusion h).toRingHom
  let v := pullback.fst z i
  let y := pullback.snd z i
  have s : IsPullback v y z i := IsPullback.of_hasPullback z i
  have := isReduced_field_baseChange s
  obtain ⟨M,r,L,k,proj,sur,iso,dr,sm,hn,hk⟩ := res v y s
  obtain ⟨τ,w,_,sw,hw⟩ := lift_place s sz hu
  have ey : y ≫ i ≫ b = (v ≫ a) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  obtain ⟨hp,onto,ip,dp,sp,qc,get⟩ := comparison_fibre ey L hn sw hw dr hk
  exact ⟨_,_,hp,onto,ip,dp,sp,qc,fun h ↦ certificate_trans s (get h)⟩
end Comparison

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffineHom D.p]

/-- `Component52.certificate_of_isolated_node` without `hf` on the node.
    The ambient singularity bound and the dimension bound on the node are unchanged. -/
theorem certificate_of_surface_node [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) {Z : Scheme.{0}} {z : Z ⟶ Sp K} {a : Z ⟶ D.U}
    (e : z ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift z a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (A : AtlasAction D a z)
    (hd : topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ≤ 2) :
    HasAtlasCertificate D a z := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have := node_isReduced_baseChange e sz
  have : IsSFT π := {}
  have : IsAffine (pullback z (Sp.map ρ)) := isAffine_of_isAffineHom π
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  obtain ⟨M,p,proj,_,iso,_,sm,qc,get⟩ :=
    reduce_surface e hd sz (A.baseChange_equivariant sz)
  obtain ⟨U,_,T,O,V,g,τ,j,wj,_,_,_,_,op,dj,_,_,_,ft,et,_,_,ret,extend⟩ :=
    extension_problem ec P (A.baseChange sz) (positive_field_pullback sz pos) hd dim hp p
  have := IsProjective.isProper p
  have : IsSeparated (U.ι ≫ p ≫ π) := by infer_instance
  have : IsSFT (U.ι ≫ p ≫ π) := {}
  exact get (extend (extend_of_returns g τ j wj ret))

end Positive.Whole.Split53
end
