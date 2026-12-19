import SelectedFrame
import WindowImmersion
import RelativeEnumeration

/-! # The normalized step with an immersed affine window

We only test finite Cartesian comparisons whose restriction to a smooth
finite étale chart is an immersion into the input fibre. One choice of
connected charts and of its centralizer covering suffices for each test.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H]
variable {T : SchFT ℂ} {J₀ : ComplexAtlas R₀} {σ : Sp ℂ ⟶ S}

/-- Algebraic facts proved for the chosen normalized component and window.
Its comparison with the complex fibre is finite, and on the window it is
an immersion. No analytic data are used in this definition. -/
structure ImmersedPatch (J₀ : ComplexAtlas R₀) where
  R : Atlas (Sp ℂ)
  [laws : GroupoidLaws R]
  J : ComplexAtlas R
  base : J.base = R.p
  [affine : IsAffine R.U]
  normal : nnNormal R.U
  conn : SaturatedConnected J
  pos : 0 < topologicalKrullDim R.U
  f : J.obj ⟶ J₀.obj
  [finite : IsFinite f.hom]
  b : R.R ⟶ R₀.R
  [arr : IsFinite b]
  source : b ≫ R₀.s = R.s ≫ f.hom
  target : IsPullback b R.t R₀.t f.hom
  patch : FinitePatch J
  [immersed : IsImmersion (patch.v ≫ f).hom]

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed FinitePatch.ne FinitePatch.inc FinitePatch.onto
  FinitePatch.et FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

variable {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}

/-- Selection of the actual frame system is independent of the estimates. -/
theorem ImmersedPatch.frames (I : ImmersedPatch J₀) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal) :
    Nonempty (SelectedFrame G H L I.f I.patch) :=
  SelectedFrame.exists_of_comparison I.normal I.pos I.patch I.f I.b I.source I.target.w
    orb hol horizontal

/-- The estimate now uses one system of frames on the finite affine window. -/
def FiniteFibreEstimates (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (J₀ : ComplexAtlas R₀)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) : Prop :=
  ∀ I : ImmersedPatch J₀, ∃ F : SelectedFrame G H L I.f I.patch,
    RankSections F.B F.C.covering F.C.laws

theorem FibreEstimates.finite (h : FibreEstimates G H J₀ L) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal) : FiniteFibreEstimates G H J₀ L := by
  intro I
  obtain ⟨F⟩ := I.frames (H := H) orb hol horizontal
  refine ⟨F,F.sections ?_⟩
  exact h I.R I.J I.base I.affine I.normal I.conn I.pos I.f I.b I.source I.target
    I.patch.O I.patch.T I.patch.v I.patch.g I.patch.ne I.patch.inc I.patch.onto I.patch.et
    I.patch.sm I.patch.qp I.patch.orbit I.patch.irr I.patch.pos I.patch.dense

/-- Select the actual normalized component first, then restrict the closed
node to the smooth open. The comparison at this point is an immersion. -/
theorem AtlasData.of_finite_part [IsAffine D.U] {R : Atlas (Sp ℂ)} [GroupoidLaws R]
    (J : ComplexAtlas R) (hp : J.base = R.p) (hconn : SaturatedConnected J)
    (hc : IsClosedImmersion (prod.lift W.π a)) (hσ : W.π ≫ σ = a ≫ D.p)
    (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    (hn : nnNormal U.ι.normalization)
    (e : J.obj ⟶ normScheme W U) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hd : 0 < topologicalKrullDim R.U) (hdense : Dense ((e ≫ normMap W U).hom ⁻¹' (U : Set W.X)))
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ normMap W U).hom ≫ a))
    (src : R.s ≫ (e ≫ normMap W U).hom ≫ a = l ≫ D.s)
    (P : RelativeScalarAtlas D σ J₀) (est : FiniteFibreEstimates G H J₀ L) :
    AtlasData D (normMap W U) a U := by
  have : IsFinite (normMap W U).hom := inferInstanceAs (IsFinite U.ι.fromNormalization)
  have : IsAffine (normScheme W U).X := node_affine hc (normMap W U)
  have hf : IsAffine R.U := isAffine_of_isAffineHom e.hom
  have hn' := nnNormal_of_open e.hom hn
  have : IsFinite (e ≫ normMap W U).hom :=
    inferInstanceAs (IsFinite (e.hom ≫ (normMap W U).hom))
  obtain ⟨f,hfin,hu,b,hb,_,hs,pb⟩ := P.finite_comparison J hσ.symm hc (e ≫ normMap W U) l tgt src
  obtain ⟨Q,hsub⟩ := FinitePatch.exists_in J hp hn' hconn hd ((e ≫ normMap W U).hom ⁻¹ᵁ U) hdense
  have good : range ((Q.v ≫ e) ≫ normMap W U).hom ⊆ range U.ι := by
    rw [Category.assoc,U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hsub (mem_range_self x)
  have imm := P.window_immersion hσ hc U e Q.v f hu good
  let I : ImmersedPatch J₀ := ⟨R,J,hp,hn',hconn,hd,f,b,hs,pb,Q⟩
  obtain ⟨F,sec⟩ := est I
  exact F.atlas hn' e l tgt src good sec

/-- The theorem demands no quotient, immersion or frame data from the input. -/
theorem normalStep_of_finite_relative [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    (P : RelativeScalarAtlas D σ J₀) (est : FiniteFibreEstimates G H J₀ L) :
    PlaceFiber.NormalStepAt D σ := by
  intro W a hσ _ hd _ hc U hq hf _ hi _ ha hn he
  obtain ⟨h,_,hb,hs⟩ := he
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have laws := NormAction.laws D U a h hb hs
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a h hb hs) (positive_normalization U hd)
  have laws' := C.laws
  have ht := C.target (NormAction.target D U a h hb hs)
  have hs' := C.source (NormAction.source D U a h hb hs)
  rw [← Category.assoc] at ht hs'
  have hp : C.complex.base = C.atlas.p := C.e.over.symm
  have hnorm : IsFinite (normMap W U).hom := hf
  have hop : IsOpenImmersion C.inc.hom := C.op
  have hcl : IsClosedImmersion C.inc.hom := C.cl
  exact (AtlasData.of_finite_part C.complex hp C.saturatedConnected hc hσ U hn C.inc C.pos
    (part_dense U C.inc) _ ht hs'.w.symm P est).interior.pair.cover

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable {J : ComplexAtlas D} (P : PolarizedCover J)

def FiniteEstimate : Prop :=
  letI := finiteDimensional_real P.b
  FiniteFibreEstimates P.Γ P.W J (J.liftReduced P.selected)

theorem finiteEstimate_of_estimate (h : P.Estimate) : P.FiniteEstimate := by
  let := finiteDimensional_real P.b
  exact FibreEstimates.finite h (J.germOrbits_liftReduced P.orbits)
    (holAt_subgroupAction P.b P.Q P.c P.form P.Γ P.pres)
    (J.branchHorizontal_liftReduced P.horizontal)
end PolarizedCover

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  {d w k : ℕ} (T : ZeroJoin.Chart D A B C d w k) (σ : Sp ℂ ⟶ S)

theorem normalStep_of_finite_estimate [S.IsSeparated] [GroupoidLaws D]
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), P.FiniteEstimate) :
    PlaceFiber.NormalStepAt D σ := by
  have := ChartFiniteType.obj_affine T
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨P,est⟩ := lifts
  let := P.addW
  let := P.modW
  let := P.normV
  let := P.modV
  let := P.finV
  let := P.count
  let := P.flagAction
  let := FlagIsometry.finiteDimensional_real P.b
  exact normalStep_of_finite_relative (RelativeDiagonal.scalarAtlas D σ) est

#print axioms ImmersedPatch.frames
#print axioms FibreEstimates.finite
#print axioms AtlasData.of_finite_part
#print axioms normalStep_of_finite_relative
#print axioms PolarizedCover.finiteEstimate_of_estimate
#print axioms normalStep_of_finite_estimate
end Positive.Active
end
