import WholeArcWindow
import DengLastDet

/-! # A block determinant on one complex pullback of a ground-field node

The object of `PlaceSheet` is a cartesian realization of the given K-node,
not a new arbitrary complex node. Its existence at every depth is proved
before asking for any Higgs data. `NodeDeterminants` still requires a suitable
splitting, arrows, nonzero initial morphism and positivity on one such sheet.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
  SheetModel.smooth SheetModel.proj
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))

/-- Positivity of the inverse determinant of the actual last image. The
length, last locally free piece, and nonvanishing wedge are not inputs. -/
def BlockDet : Prop :=
  ∃ (V : ModSh.{0,0,0} X.T.B.Z.X.𝒪) (Q : Fin (l+2) → ModSh.{0,0,0} X.T.B.Z.X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi Q))
    (θ : ∀ j : Fin (l+1), (Q j.succ).Hom
      ((Q j.castSucc).tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor)))
    (j : (X.T.B.μ.hom.lineMap X.D).toMod.Hom (Q (Fin.last (l+1)))) (hj : j ≠ 0),
    let hQ := vb_of_split hV e
    let C := gradingOfBlocks Q hQ θ
    Approximable (X.T.lastDet C j hj (gradingOfBlocks_spec Q hQ θ).1.le
      (gradingOfBlocks_last_vb Q hQ θ))⁻¹

theorem BlockDet.cut {X : F.SectionModel (l+1)} (h : X.BlockDet) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨V,Q,hV,e,θ,j,hj,hd⟩ := h
  exact X.cut_of_block_det Q hV e θ j hj hd

#print axioms BlockDet.cut
end Positive.Active.SelectedFrame.SectionModel

namespace Positive.Whole
open NumberField Q478.External
attribute [local instance] NormalModification.qc FinitePatch.inc PolarizedCover.addW
  PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
local instance coverFiniteDet {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    (P : PolarizedCover J) : FiniteDimensional ℝ P.W := FlagIsometry.finiteDimensional_real P.b

variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))

/-- One realization, one smooth-locus normalization, one part, one patch,
and one deep sheet. No section of a canonical bundle is included. -/
structure PlaceSheet (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (l : ℕ) where
  Y : Scheme.{0}
  v : Y ⟶ Z
  y : Y ⟶ Sp ℂ
  sq : IsPullback v y z (Sp.map ρ)
  ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p
  [affine : IsAffine Y]
  [ft : LocallyOfFiniteType y]
  [closed : IsClosedImmersion (pullback.lift y (v ≫ α) ec)]
  B : AtlasAction D (v ≫ α) y
  N : NormalModification B
  smooth : N.O = y.smoothLocus
  C : Positive.Active.Part (N.complex ec)
  Q : FinitePatch C.complex
  hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (N.O.ι.fromNormalization ⁻¹' (N.O : Set Y))
  X : (N.frameOn ec C Q hQ L.cover).SectionModel l

attribute [local instance] PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
variable {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

omit [NumberField K] in
/-- All the data prior to the block determinant test exist, even with the
pullback and depth prescribed. Reducedness is needed only over K. -/
theorem exists_place_sheet [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    [AlgebraicGeometry.IsReduced Z] (hd : 0 < topologicalKrullDim Z)
    (hs : NodeSaturated D α z) {Y : Scheme.{0}} {v : Y ⟶ Z} {y : Y ⟶ Sp ℂ}
    (sq : IsPullback v y z (Sp.map ρ)) (l : ℕ) :
    ∃ P : PlaceSheet ρ L z α l, P.Y = Y ∧ HEq P.v v ∧ HEq P.y y := by
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
  have hc := node_relative_closed_baseChange e sq ec
  have := mono_prod_lift_of_relative_closed ec
  obtain ⟨B⟩ := atlasAction_baseChange_of_closed sq e hs
  obtain ⟨N,hn⟩ := B.normal_modification
  obtain ⟨C,Q,hQ,⟨X⟩⟩ := N.exists_section_data ec L (positive_field_pullback sq hd) l
  exact ⟨⟨Y,v,y,sq,ec,B,N,hn,C,Q,hQ,X⟩,rfl,HEq.rfl,HEq.rfl⟩

omit [GroupoidLaws D] in
/-- The relative closed immersion determines the transport morphism. In
particular the chosen sheet need not carry a comparison to a K-action. -/
private theorem action_eq_of_closed {Y : Scheme.{0}} {a : Y ⟶ D.U} {y : Y ⟶ Sp ℂ}
    {c : Sp ℂ ⟶ S} (ec : y ≫ c = a ≫ D.p) [IsClosedImmersion (pullback.lift y a ec)]
    (B B' : AtlasAction D a y) : B = B' := by
  have h : B.act = B'.act := by
    apply (cancel_mono (pullback.lift y a ec)).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, B.over, B'.over]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, B.source, B'.source]
  cases B
  cases B'
  rw [AtlasAction.mk.injEq]
  exact h

variable {ρ L} {l : ℕ}

/-- Compare a single algebraic window with *any* ground-field normalization
used by `ComplexPatches`. No descent of a Higgs field or of `L` is needed. -/
theorem PlaceSheet.complex_of_window (P : PlaceSheet ρ L z α l)
    [LocallyOfFiniteType z] {A : AtlasAction D α z} (M : NormalModification A)
    (hm : M.O = z.smoothLocus)
    (hw : ComplexWindow P.N.action (P.N.O.ι.fromNormalization ⁻¹ᵁ P.N.O)) : M.Complex := by
  have h : ∃ N : NormalModification P.B, N.O = P.y.smoothLocus ∧
      ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O) := ⟨P.N,P.smooth,hw⟩
  rw [action_eq_of_closed P.ec P.B (A.baseChange P.sq)] at h
  obtain ⟨N,hn,hw'⟩ := h
  exact M.complex_of_place P.sq N hm hn hw'

omit [NumberField K] in
/-- Use the same patch, twist, realization and embedding as in the test. -/
theorem PlaceSheet.window_of_det (P : PlaceSheet ρ L z α (l+1)) (h : P.X.BlockDet) :
    ComplexWindow P.N.action (P.N.O.ι.fromNormalization ⁻¹ᵁ P.N.O) :=
  P.N.window_of_minimal_section P.ec L ⟨P.C,P.Q,P.hQ,l+1,P.X,h.cut⟩

variable (ρ L)

/-- This is the additional geometry, not Hypothesis 2.1. The universal
quantifier is over nodes of the K-fibre, not nodes of the complex atlas. -/
def NodeDeterminants : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z →
    ∃ (l : ℕ) (P : PlaceSheet ρ L z α (l+1)), P.X.BlockDet

theorem complex_patches_of_node_determinants (h : NodeDeterminants ρ L) :
    ComplexPatches D b := by
  intro Z z α e hc hr hd hs ha ht A M hm _
  obtain ⟨l,P,hP⟩ := h Z z α e hd hs
  exact P.complex_of_window M hm (P.window_of_det hP)

#print axioms exists_place_sheet
#print axioms PlaceSheet.complex_of_window
#print axioms PlaceSheet.window_of_det
#print axioms complex_patches_of_node_determinants
end Positive.Whole
end
