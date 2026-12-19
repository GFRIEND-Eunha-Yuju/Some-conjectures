import WholeHypothesisCut
import DengMarkedWindow

/-! # Marked graded data on connected arithmetic nodes

A starting `PlaceSheet` fixes the pullback and the part of its normalization.
The compactification, degree and depth of the effective comparison can all
change, but the conclusion uses the same restriction of the same local system.
The comparison in this file is a sufficient geometric condition, not a field
of the local lift required by Definition 1.2.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External Bridge434.Jac OAI.NumberTheory.Vojta.Geometry
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option synthInstance.maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.HypothesisCut
open Positive.Output PlaceRaw PlaceDecodeSearch PlaceCount
universe u v i
open Filter Bridge434.Cech Positive.Active Positive.PathGeneration Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume Q478.Hodge Q478.Twelve.PeriodFrames
open OrderComparison Resolved PathGeneration.LocalSystem
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc FinitePatch.irr
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm
  FinitePatch.qp FinitePatch.fin FinitePatch.aff FinitePatch.smT FinitePatch.affT
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open PlaceDecode PlaceInput PlaceCodes PlacePresentation PlaceNormalize PlaceSyntax PlaceDeep
open Descent AtlasComparison AtlasYoneda StackTransport
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
attribute [local instance] finiteReal RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count

open Q478.Cover SelectedFrame.Restriction
attribute [local instance] SelectedFrame.Restriction.top
section General
open scoped TensorProduct
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
  {F : SelectedFrame G H L f Q}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- The target is obtained on the specified realization itself, with no
replacement of its finite quotient or loss of its kernel inequality. -/
theorem open_of_blocks {d : ℕ} {X : F.SectionModel (d+1)} (hd : X.BlockDet) :
    OpenTarget X.T.A := by
  have := Smooth.isReduced Q.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced Q.O.X
  have := X.T.real.2.1
  have := X.T.B.irr
  have := X.T.B.smooth
  have := X.T.B.integral
  have := X.T.B.proj
  have := X.T.B.op
  have := X.T.B.inc
  have : Etale (X.T.B.v ≫ X.T.π).hom := inferInstanceAs (Etale (X.T.B.v.hom ≫ X.T.π.hom))
  have hdim := (Q.pos.trans_eq (Resolved.etale_dim (X.T.B.v ≫ X.T.π)).symm).trans_eq
    (Resolved.etale_dim X.T.B.w)
  have : IsDominant X.T.B.w.hom := ⟨X.T.B.dense⟩
  exact OpenTarget.of_pair (X := X.T.A) (Y := X.T.B.Z) hdim ((X.T.hyperplane_iff X.j).mp hd.cut)
    X.T.B.v.hom X.T.B.w.hom (X.T.B.w.over.trans X.T.B.v.over.symm)

/-- With no target, each sufficiently large multiple of a single big
marked degree gives simultaneous obstructions at *all* depths. The finite
quotient may be required to refine any prescribed starting quotient. -/
theorem no_marked_on_refinements (r : F.Restriction) (ht : ¬ QuotientTarget r)
    (W : WindowCompletion Q.O) (hb : UpperBig h W) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ k : ℕ in atTop, 0 < k ∧
      ∀ (d : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ (U : W.T.X.Line) (T : r.Twisted W U (d+1)) (j : ProjectiveEmbedding T.B.Z.π)
          (hu : UpperPower h W (n*k) U),
          T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
          let X : F.SectionModel (d+1) := ⟨r,W,U,T,j⟩
          ¬ X.BlockDet ∧ ∀ A : X.MarkedGrading h (n*k), ¬ A.DiscComparison hu := by
  obtain ⟨n,hn,he⟩ := choose_marked (F := F) h W hb
  refine ⟨n,hn,?_⟩
  filter_upwards [he] with k hk
  refine ⟨hk.1,fun d start => ?_⟩
  obtain ⟨U,T,j,hu,hs,hle,hc⟩ := hk.2 r d start
  refine ⟨U,T,j,hu,hs,hle,?_⟩
  intro X
  exact ⟨fun hd => ht (quotient_of_sheet (T.hasSheet_of_section j hd.cut)),
    fun A hA => ht (quotient_of_sheet (hc A hA).2.2)⟩
end General

section Patch
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}
  (P : PlaceSheet ρ L z α l)
local notation "F₀" => P.N.frameOn P.ec P.C P.Q P.hQ L.cover
private theorem compatible_on_place : PureFrameGrading.Compatible L.cover.b L.cover.Γ (F₀).A (F₀).q :=
  PureFrameTate.selected_compatible L.charts F₀
local notation "c₀" => compatible_on_place P

/-- The degree, the base extension, and the graded structure only need
work on one resolution of one refinement. We make no assertion about the
arbitrary starting depth `l`. -/
def MarkedRefinement : Prop :=
  ∃ (W : WindowCompletion P.Q.O) (U : W.T.X.Line) (d : ℕ)
    (T : P.X.r.Twisted W U (d+1)) (j : ProjectiveEmbedding T.B.Z.π),
    T.q.map.ker ≤ P.X.T.q.map.ker ∧
      MarkedTest c₀ (⟨P.X.r,W,U,T,j⟩ : (F₀).SectionModel (d+1))

theorem marked_refinement_realization (h : MarkedRefinement P) :
    ∃ (q : FiniteImage ((F₀).C.loopGroup P.X.r.b)) (X : SchFT ℂ) (τ : X ⟶ P.Q.O),
      q.map.ker ≤ P.X.T.q.map.ker ∧ Realizes P.X.r.monodromy q τ ∧ OpenTarget X := by
  obtain ⟨W,U,d,T,j,hle,hM⟩ := h
  exact ⟨T.q,T.A,T.π,hle,T.real,open_of_blocks (marked_block c₀ hM)⟩

theorem marked_refinement_target (h : MarkedRefinement P) : QuotientTarget P.X.r := by
  obtain ⟨q,X,τ,_,hr,ho⟩ := marked_refinement_realization P h
  exact ⟨q,X,τ,hr,ho⟩

end Patch

section Nodes
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Only action-connected K-nodes, not all complex subvarieties. -/
def ConnectedMarked : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
        (P : PlaceSheet ρ L z α l), MarkedRefinement P

omit [NumberField K] in
theorem targets_of_connected_marked (h : ConnectedMarked.{i} T b) : ConnectedTargets.{i} T b := by
  intro Z z α e hc hr hd C hC
  obtain ⟨ρ,L,l,P,hP⟩ := h Z z α e hd C hC
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact ⟨ρ,L,l,P,marked_refinement_target P hP⟩

theorem condition_of_connected_marked (h : ConnectedMarked.{i} T b) : CertificateCondition D b :=
  condition_of_connected_targets T b (targets_of_connected_marked T b h)
end Nodes

/-- Geometric input on connected marked refinements is still required.
It is not fed to the enumerating program. -/
theorem enumeration_of_marked_for_lifts
    (step : ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (rows : List (List (𝓞 K))) (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      {d w k : ℕ} (T : Chart D U A B d w k) (ρ : K →+* ℂ),
      letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
        ConnectedMarked.{i} T h.generic) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True) := by
  apply enumeration_of_connected_targets_for_lifts
  intro K _ rows S h D _ U A B _ _ _ _ d w k T ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro L
  exact targets_of_connected_marked T h.generic (step K rows S h D T ρ L)

#print axioms open_of_blocks
#print axioms marked_refinement_realization
#print axioms marked_refinement_target
#print axioms no_marked_on_refinements
#print axioms targets_of_connected_marked
#print axioms condition_of_connected_marked
#print axioms enumeration_of_marked_for_lifts
end Positive.Whole.HypothesisCut
end
