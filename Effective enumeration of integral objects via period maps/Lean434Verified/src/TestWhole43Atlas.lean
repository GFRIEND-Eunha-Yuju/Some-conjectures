import TestWhole43Transport
import WholeMinimalWindow
import PureFrameTate

/-! §4.1. The finite pullback on the full normalization, including the
zero-dimensional components. All transition maps use the actual arrows. -/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.PathGeneration.FlagIsometry Q478.Hodge Q478.Hodge.PeriodTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.Whole43
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀}
  {J : ComplexAtlas R} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G W : Type} [Group G] [MulAction G (Flag M)]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]

/-- A local system given by descent on the open chart refinement. The
transition family is *definitionally* the locally constant `Span.transport`.
Its domain includes arrows with distinct charts over the same point. -/
structure Descent (J : ComplexAtlas R) (W : Type) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W]
    {U : J.obj.ratPt → Set J.obj.ratPt} {q : J.obj.ratPt → J.obj.ratPt → Flag M}
    (C : Charts G U q J.source J.target) : Prop where
  cover : ∀ x, ∃ i, x ∈ U i
  comp : ∀ (z : Pairs J.source J.target) (i j k : J.obj.ratPt)
    (hi : J.source z.val.1 ∈ U i) (hj : J.target z.val.1 ∈ U j) (hk : J.target z.val.2 ∈ U k),
    ((C.span i j).transport ℝ W ⟨z.val.1, hi, hj⟩).trans
      ((C.span j k).transport ℝ W ⟨z.val.2, show J.source z.val.2 ∈ U j from z.property ▸ hj, hk⟩) =
    (C.span i k).transport ℝ W ⟨J.composition.mul z,
      by change J.source (J.composition.mul z) ∈ U i; rwa [J.composition.src],
      by change J.target (J.composition.mul z) ∈ U k; rwa [J.composition.tgt]⟩
  unit : ∀ i x (hi : x ∈ U i),
    (C.span i i).transport ℝ W ⟨J.identityPt x, by change J.source (J.identityPt x) ∈ U i; rwa [J.es],
      by change J.target (J.identityPt x) ∈ U i; rwa [J.et]⟩ =
      AlgEquiv.refl

/-- Both the lift and the centralizer charts are kept, with no `Part`,
coarse patch, reference vector space or distinguished point. -/
structure Family (G W : Type) [Group G] [MulAction G (Flag M)]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (f : J.obj ⟶ J₀.obj) where
  U : J.obj.ratPt → Set J.obj.ratPt
  q : J.obj.ratPt → J.obj.ratPt → Flag M
  mem : ∀ i, i ∈ U i
  conn : ∀ i, IsConnected (U i)
  sub : ∀ i, U i ⊆ f.pt ⁻¹' (L (f.pt i)).dom
  eq : ∀ i, q i = (L (f.pt i)).extend ∘ f.pt
  hol : ∀ i, ∀ y, HolAt ((U i).domRestrict (q i)) y
  discrete : ∀ i p, IsDiscrete (U i ∩ q i ⁻¹' {p})
  horizontal : ∀ i, ChartHorizontal (U i) (q i)
  immersion : ∀ i, ChartImmersion (U i) (q i)
  charts : Charts G U q J.source J.target
  descent : Descent J W charts

theorem family_of_finite [IsAffine R.U] [Countable G] (hn : nnNormal R.U)
    (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R)
    (hs : b ≫ R₀.s = R.s ≫ f.hom) (ht : b ≫ R₀.t = R.t ≫ f.hom)
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (hor : ∀ x, (L x).BranchHorizontal) : Nonempty (Family G W L f) := by
  have : IsSFT J.obj.π := J.objFT
  have : IsQuasiProjective J.obj.π := IsQuasiProjective.of_affine J.obj.π
  have := ret_ratPt_locallyPathConnected J.obj
  let K := fun i ↦ LiftGerm.pullbackFinite f i (L (f.pt i))
  have ok : J.GermOrbits G K := orb.pullbackFinite f (arrows_of_squares J J₀ f b hs ht)
  have nb (i : J.obj.ratPt) := (LocallyConnectedSpace.open_connected_basis i).mem_iff.mp
    ((K i).isOpen.mem_nhds (K i).mem)
  choose U hU sub using nb
  have ho (i) := (hU i).1
  have mem (i) := (hU i).2.1
  let q := fun i ↦ (K i).extend
  have arrows (i j r) (hi : J.source r ∈ U i) (hj : J.target r ∈ U j) :
      ∃ g : G, g • q i (J.source r) = q j (J.target r) := by
    dsimp only [q]
    rw [(K i).extend_eq (sub i hi),(K j).extend_eq (sub j hj)]
    exact ok i j r _ _
  have hd (i) := (K i).discrete_restrict (sub i)
  have hh (i) : ChartHorizontal (U i) (q i) := by
    intro n c z hz h
    exact LiftGerm.chartHorizontal_pullbackFinite_of_branches f i (L (f.pt i)) (hor _) c z hz (sub i h)
  have hq (i) := (K i).hol_restrict (sub i)
  have hc (i) := (hU i).2.2
  have C : Charts G U q J.source J.target :=
    J.charts_of_orbit (flag_locallyHolSeparated M) hn ho hc hol hq arrows
  exact ⟨⟨U, q, mem, hc, sub, fun i => LiftGerm.extend_pullbackFinite .., hq, hd, hh,
    fun i => ChartHorizontal.immersion (q := q i) (hh i) (ho i) (fun _ hx => isolated_of_discrete_lift (ho i) (hd i) hx),
    C, ⟨fun x => ⟨x,mem x⟩, C.whole_comp W J.composition,
      C.whole_unit W J.identityPt (J.unit.continuous_pt _) J.es J.et⟩⟩⟩
end Positive.Whole43

namespace Positive.Whole.NormalModification
open Positive.Whole43
attribute [local instance] NormalModification.qc PolarizedCover.addW PolarizedCover.modW
  PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV PolarizedCover.count PolarizedCover.flagAction
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z] [GroupoidLaws D]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π] [IsSFT (pullback.fst b D.p)]
local notation "p" => M.O.ι.fromNormalization

def wholeFibre43 : (M.complex e).obj ⟶ (RelativeDiagonal.J₀ D b).obj :=
  ⟨p ≫ pullback.lift π a e, by
    change (p ≫ pullback.lift π a e) ≫ pullback.fst b D.p = p ≫ π
    rw [Category.assoc,pullback.lift_fst]⟩

variable [IsClosedImmersion (pullback.lift π a e)]

/-- Actual finite comparison on the entire normalization. -/
theorem wholeFamily43 (P : PolarizedCover (RelativeDiagonal.J₀ D b)) :
    Nonempty (Family P.Γ P.W ((RelativeDiagonal.J₀ D b).liftReduced P.selected) (M.wholeFibre43 e)) := by
  have : IsAffine (M.complexGroupoid e).U := M.affine
  let B := RelativeDiagonal.scalarAtlas D b
  let f := M.wholeFibre43 e
  have hf : IsFinite f.hom := by
    have := M.finite
    change IsFinite (p ≫ pullback.lift π a e)
    infer_instance
  have hu : f.hom ≫ B.u = p ≫ a := by
    change (p ≫ pullback.lift π a e) ≫ pullback.snd b D.p = _
    rw [Category.assoc,pullback.lift_snd]
  obtain ⟨hs,ht⟩ := M.cartesian e
  obtain ⟨k,ks,kt,_⟩ := B.arrow_map (M.complex e) f (pullback.fst D.t (p ≫ a))
    (by rw [hu]; exact ht.w) (by rw [hu]; exact hs.w.symm)
  exact family_of_finite (J := M.complex e) (J₀ := RelativeDiagonal.J₀ D b) M.normal f k ks kt
    ((RelativeDiagonal.J₀ D b).germOrbits_liftReduced P.orbits)
    (holAt_subgroupAction P.b P.Q P.c P.form P.Γ P.pres)
    ((RelativeDiagonal.J₀ D b).branchHorizontal_liftReduced P.horizontal)
end Positive.Whole.NormalModification
#print axioms Positive.Whole43.family_of_finite
#print axioms Positive.Whole.NormalModification.wholeFamily43
