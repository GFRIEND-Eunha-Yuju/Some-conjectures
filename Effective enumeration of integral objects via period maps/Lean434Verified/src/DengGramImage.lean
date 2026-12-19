import DengGramBound
import DengGradeWindow

/-! # The Plücker density of the terminal contraction in the zero-weight flag

Use the actual incidence inclusions, adjacent quotients, and terminal base
change.  The raw density bound does not require a constant-rank hypothesis
on the open sheet.  Nondegeneracy is a separate interior question.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.AlgebraicBlocks.AnalyticFlag

/-- The entire last step is used at the top of the window.  At every
other index take the canonical projection onto the adjacent quotient. -/
def blockProjection {Y : SchFT ℂ} {l : ℕ} (T : AnalyticFlag Y l) (i : Fin (l+2)) :
    { q : (T.step i).Hom (T.block i) // ∀ z, Surjective (q z) } := by
  cases i using Fin.lastCases with
  | last =>
    rw [T.block_last]
    exact ⟨ModSh.Hom.id _, fun _ ↦ surjective_id⟩
  | cast i =>
    rw [T.block_cast]
    exact ⟨(T.inc i).range.mkQ, (T.inc i).range.mkQ_surjective⟩

/-- Keep the incidence embedding before unfolding the large zero-weight atlas. -/
def Nested.embedStep {Y : SchFT ℂ} {l : ℕ} {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {P : Fin (l+2) → M.Sub} {a : ∀ i : Fin (l+1), P i.succ ≤ P i.castSucc}
    (U : Nested P a) (i : Fin (l+2)) : (U.flag.step i).Hom M := (P i).subtype

/-- Reduce the two projections of `grading` before specializing the flag. -/
def matchBlocks {Y : SchFT ℂ} [IsProjective Y.π] {l k : ℕ} {D : Set Y.X}
    {E N : ModSh.{0,0,0} Y.X.𝒪} {f : E.Hom (N.tensor (logCotangent Y.π D))}
    (T : AnalyticFlag Y l) (ha : T.Ambient) (θ : T.Arrows D)
    (W : BlockRead.Matched (T.grading ha θ).P (fun i ↦ ((T.grading ha θ).θ i).glue) k f) :
    BlockRead.Matched T.block (fun i ↦ (θ i).glue) k f := W

#print axioms blockProjection
end Positive.Active.Deng.AlgebraicBlocks.AnalyticFlag

namespace Positive.Active.Deng.SatSingular.GramImage
open GramTransition BlockRead
variable {Z : SchFT ℂ} {D : Set Z.X} {r : ℕ}
    {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {E N : ModSh.{0,0,0} Z.X.𝒪} (j : E.Hom N)
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H) (S : N.Sub)

/-- First take the image over the analytic local ring, then evaluate. -/
def fibreSpan (p : Off D) : Submodule ℂ (H p) :=
  Submodule.span ℂ ((J p) '' (localImage u p.val S : Set (B p.val)))

theorem fibreSpan_eq (hj : j.range = S) (p : Off D) :
    fibreSpan u J S p = Submodule.span ℂ (Set.range fun t : E p.val.val.support ↦
      J p (u p.val (j p.val.val.support t))) := by
  unfold fibreSpan
  rw [read_span, ← hj]
  apply congrArg (Submodule.span ℂ)
  ext w
  constructor
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨t,rfl⟩ := hv
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨_,⟨t,rfl⟩⟩,rfl⟩

/-- A numerical rank test suffices to extract independent *regular*
columns.  There is no prescribed tuple, even locally. -/
theorem regular_columns (hj : j.range = S) (p : Off D) [FiniteDimensional ℂ (H p)]
    (hr : r ≤ finrank ℂ (fibreSpan u J S p)) :
    ∃ v : Fin r → E.Raw, (∀ i, E.RegAt p.val.val.support (v i)) ∧
      LinearIndependent ℂ (GramBound.columns j u J p (fun i ↦ v i p.val.val.support)) := by
  let val : E p.val.val.support → H p := fun t ↦ J p (u p.val (j p.val.val.support t))
  rw [fibreSpan_eq j u J S hj p] at hr
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range val)
  choose t ht using fun i : Fin r ↦ hf (Fin.castLE hr i)
  choose v hv ev using fun i ↦ E.exists_regAt (t i)
  refine ⟨v,hv,?_⟩
  have he : GramBound.columns j u J p (fun i ↦ v i p.val.val.support) = f ∘ Fin.castLE hr := by
    funext i
    change val (v i p.val.val.support) = _
    rw [ev,ht]
    rfl
  rw [he]
  exact hi.comp _ (Fin.castLE_injective hr)

section Interior
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
variable {l k : ℕ} {L T : ModSh.{0,0,0} Z.X.𝒪}
  {P : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Z.ratPt)} {d : AnalyticMaps P L}
  {θ : N.Hom (T.tensor L)} (W : Matched P d k θ)
  (J' : Readout (P W.index) H)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

/-- Conditions on the analytic block only, independent of the rank and
of the image subsheaf.  In particular no tuple, nonzero minor, Gram
matrix, growth bound or positivity of a determinant is part of this test. -/
def PolarizedAt (M : Model V) (p : Off D) : Prop :=
  ∃ (m : ℕ) (q : Z.ratPt → Cn m) (F : Cn m → Flag M) (b : ℤ)
    (a : ∀ z : Z.ratPt, P W.index z →ₛₗ[fibreEval z] V),
    HolAt q p.val ∧ Horizontal (fun z ↦ (F z).fil) (q p.val) ∧
    (∀ v, ∃ t : ((P (prev W.index)).tensor ((Z.π.anHolMap cxPt).pullMod L)) p.val →ₛₗ[fibreEval p.val] V,
      ∀ w, lowering F (q p.val) v (a p.val w) = t (outgoing P d W.index p.val w)) ∧
    (∀ s : (P W.index).Raw, (P W.index).RegAt p.val s →
      ∃ f, IsSection (fun z ↦ (F z).fil) (q p.val) b f ∧
        ∀ᶠ z in 𝓝 p.val, a z (s z) = (F (q z)).Q b (f (q z))) ∧
    ∀ᶠ z in 𝓝 p.val, ∀ (hz : z.val.support ∉ D) (v w : P W.index z),
      inner ℂ (J' ⟨z,hz⟩ v) (J' ⟨z,hz⟩ w) = (sg b : ℂ) * M.h (a z v) (a z w)

/-- Construct the analytic determinant test from a blockwise realization.
The contraction square here is transported along the actual last match. -/
theorem columns_of_polarized (hd : IsClosed D) (hj : j.range = S)
    (p : Off D) [FiniteDimensional ℂ (H p)]
    (hr : r ≤ finrank ℂ (fibreSpan W.u J' S p)) (ha : PolarizedAt W J' M p) :
    ∃ v : Fin r → E.Raw, (∀ i, E.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ S r p.val.val (GramBound.matrix j W.u J' v) p.val := by
  obtain ⟨v,hv,hi⟩ := regular_columns j W.u J' S hj p hr
  obtain ⟨m,q,F,b,a,hq,hh,ht,hl,he⟩ := ha
  let s : Fin r → (P W.index).Raw := fun i z ↦ W.u z (j z.val.support (v i z.val.support))
  have hs (i) : (P W.index).RegAt p.val (s i) :=
    W.u.regAt (x := p.val) (s := j.rawMap (v i)) (j.regAt (hv i))
  choose f hf ef using fun i ↦ hl (s i) (hs i)
  have ho : IsOpen {z : Z.ratPt | z.val.support ∉ D} :=
    hd.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hg : ∀ᶠ z in 𝓝 p.val, GramBound.matrix j W.u J' v z = cols F b f (q z) := by
    filter_upwards [ho.mem_nhds p.property,he,eventually_all.mpr ef] with z hz hez ez
    rw [GramBound.matrix,dite_eq_left hz]
    ext i t
    change inner ℂ (J' ⟨z,hz⟩ (s i z)) (J' ⟨z,hz⟩ (s t z)) = _
    rw [hez hz,ez i,ez t]
    rfl
  refine ⟨v,hv,m,q,F,b,f,read W.u p.val (a p.val),hq,hh,hf,?_,?_,?_,hg⟩
  · rw [← hg.self_of_nhds,GramBound.matrix,dite_eq_left p.property]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi
  · intro w
    obtain ⟨t,ht⟩ := ht w
    exact ⟨read (W.v.tensor ((Z.π.anHolMap cxPt).unitMod L)) p.val t,
      contract W.u _ p.val θ _ (W.comm p.val) _ t _ ht⟩
  · intro i
    rw [← (ef i).self_of_nhds, ← hj]
    exact Submodule.subset_span ⟨⟨_,⟨v i p.val.val.support,rfl⟩⟩,rfl⟩

#print axioms columns_of_polarized
end Interior

/-! Keep the Hilbert quotient and its instances behind a single projection.
The data are algebraic or analytic maps, not estimates or metric witnesses. -/
open TorsionDet Higgs.Plucker

structure BlockMetric (D : Set Z.X) (N : ModSh.{0,0,0} Z.X.𝒪) where
  k : ℕ
  R : GeneralSNC.Descent.System D k
  P : ModSh.{0,0,0} (HolSheaf Z.ratPt)
  block : ModSh.{0,0,0} (HolSheaf Z.ratPt)
  embed : P.Hom R.bundle
  proj : P.Hom block
  onto : ∀ z, Surjective (proj z)
  map : ModSh.Map (Z.π.anHolMap cxPt) N block

namespace BlockMetric
variable (Q : BlockMetric D N)

def readout := quotientRead Q.R Q.embed Q.proj Q.onto

def rankAt (S : N.Sub) (p : Off D) : ℕ := finrank ℂ (fibreSpan Q.map Q.readout S p)

variable [IsIntegral Z.X] [Smooth Z.π] (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)

def value (p : Off D) (t : Z.X.𝒪 p.val.val.support) : ℝ :=
  GramBound.density Q.map Q.readout (GramBound.plucker Z.π hE hr hN j) p t

def logWeight : Z.ratPt → ℝ :=
  GramBound.weight Q.map Q.readout (GramBound.plucker Z.π hE hr hN j)

theorem value_slow {y : Z.ratPt} (a : Equation D y) {s : Z.X.Raw}
    (hs : (detLine Z.π hE hr).RegAt y.val.support s) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ Q.value j hE hr hN p (s p.val.val.support)) :=
  GramBound.subquotient_slow j Q.map hE hr hN Q.R Q.embed Q.proj Q.onto a hs

theorem edge (hj : j.range = S) (hi : ∀ p : Off D, r ≤ Q.rankAt S p) :
    SlowAtEdge D (detLine Z.π hE hr)⁻¹ (Q.logWeight j hE hr hN) := by
  apply GramBound.subquotient_edge j Q.map hE hr hN Q.R Q.embed Q.proj Q.onto
  intro p
  obtain ⟨v,_,hv⟩ := regular_columns j Q.map Q.readout S hj p (r := r) (hi p)
  exact ⟨_,hv⟩

/-- Composition with the inclusion into a larger ambient bundle is done
before taking densities. No cancellation at a zero of the comparison. -/
abbrev ComparisonAt {K : ModSh.{0,0,0} Z.X.𝒪} (m : K.Hom N) (i : E.Hom K)
    (hK : (saturation i).mod.FT) (hk : genericRank (saturation i).mod = r)
    (p : Off D) (t : Z.X.𝒪 p.val.val.support) : Prop :=
    Q.value (m.comp i) hE hr hN p t =
      ‖p.val.val.evalOs (detArrow Z.π hE hK hr hk (toSaturation i) p.val.val.support t)‖ ^ 2 *
        Q.value (m.comp (saturation i).subtype) hK hk hN p 1

theorem compare {K : ModSh.{0,0,0} Z.X.𝒪} (m : K.Hom N) (i : E.Hom K)
    (hK : (saturation i).mod.FT) (hk : genericRank (saturation i).mod = r)
    (p : Off D) (t : Z.X.𝒪 p.val.val.support) :
    Q.ComparisonAt hE hr hN m i hK hk p t :=
  GramBound.density_comp hE hK hr hk hN Q.map Q.readout
    (m.comp (saturation i).subtype) (toSaturation i) p t

#print axioms value_slow
#print axioms edge
#print axioms compare
end BlockMetric

#print axioms fibreSpan_eq
#print axioms regular_columns
end Positive.Active.Deng.SatSingular.GramImage

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒮" => X.r.generalSystem h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : ((X.weightData h j hb ht).flag).Ambient)
variable (θ : ((X.weightData h j hb ht).flag).Arrows X.T.B.boundary.divisor)
variable (c : X.BlockComparison h (((X.weightData h j hb ht).flag).grading ha θ) A)
local notation "T₀" => AnalyticFlag.Nested.flag (X.weightData h j hb ht)
set_option backward.isDefEq.respectTransparency true

/-- Use the projection of the actual grading without expanding the atlas. -/
def weightMatch := AnalyticFlag.matchBlocks (D := X.T.B.boundary.divisor) T₀ ha θ
  (A.terminal (T := (T₀).grading ha θ) hu c)
local notation "W₁" => A.weightMatch hu j hb ht ha θ c

private theorem bundle_eq : X.r.generalWeightBundle h X.T.B = (𝒮).bundle := by
  delta generalWeightBundle
  rfl

def weightEmbedding (i : Fin (l+2)) : ((T₀).step i).Hom (𝒮).bundle :=
  Eq.mp (congrArg (ModSh.Hom ((T₀).step i)) (bundle_eq (X := X) (h := h)))
    ((X.weightData h j hb ht).embedStep i)

local notation "a₁" => weightEmbedding (X := X) (h := h) j hb ht (BlockRead.Matched.index W₁)
local notation "q₁" => AnalyticFlag.blockProjection T₀ (BlockRead.Matched.index W₁)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "hI" => ModSh.FP.ft (X.T.lastImage_fp C₁ i₁ hi₁ hL hB)
local notation "ι₀" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁

/-- The actual terminal comparison and projection of the zero-weight flag.
There are no variables for a readout, a metric bound or a right inverse. -/
def terminalMetric : BlockMetric Δ N₁ where
  k := _
  R := 𝒮
  P := (T₀).step (W₁).index
  block := (T₀).block (W₁).index
  embed := a₁
  proj := (q₁).1
  onto := (q₁).2
  map := (W₁).u
local notation "Q₁" => A.terminalMetric hu j hb ht ha θ c

def terminalRead := BlockMetric.readout Q₁

-- Keep the heads of the specialized expressions identical to those of
-- `BlockMetric.value_slow`, without reducing the whole analytic atlas.
local notation "sD" => BlockMetric.value ι₁ Q₁ hK hrK hN
local notation "iD" => BlockMetric.value ι₀ Q₁ hI (r := R₁) rfl hN

/-- The actual saturated determinant in the kernel, measured in the
ambient graded piece by its regular Plücker extension. -/
def satDensity (p : Off Δ) (t : (Z₁).X.𝒪 p.val.val.support) : ℝ :=
  (sD) p t

/-- The corresponding density before saturation. -/
def imageDensity (p : Off Δ) (t : (Z₁).X.𝒪 p.val.val.support) : ℝ :=
  (iD) p t

/-- Every regular section, not just the wedge of a tuple of sections. -/
theorem satDensity_slow {y : (Z₁).ratPt} (a : Equation Δ y) {s : (Z₁).X.Raw}
    (hs : (detLine (Z₁).π hK hrK).RegAt y.val.support s) :
    Slow (punct Δ y) (fun p ↦ a.radius p.val)
      (fun p ↦ (sD) p (s p.val.val.support)) :=
  (Q₁).value_slow ι₁ hK hrK hN a hs

theorem imageDensity_slow {y : (Z₁).ratPt} (a : Equation Δ y) {s : (Z₁).X.Raw}
    (hs : (detLine (Z₁).π hI (r := R₁) rfl).RegAt y.val.support s) :
    Slow (punct Δ y) (fun p ↦ a.radius p.val)
      (fun p ↦ (iD) p (s p.val.val.support)) :=
  (Q₁).value_slow ι₀ hI (r := R₁) rfl hN a hs

/-- Comparison with the saturation *inside the terminal kernel*, valid
also at a zero of the determinant comparison. -/
theorem imageDensity_eq (p : Off Δ) (t : (Z₁).X.𝒪 p.val.val.support) :
    (Q₁).ComparisonAt hI (r := R₁) rfl hN (θ₁).ker.subtype j₁ hK hrK p t :=
  (Q₁).compare hI (r := R₁) rfl hN (θ₁).ker.subtype j₁ hK hrK p t

/-- Only the interior fibre dimension is tested, never a frame, a bound,
or a choice of regular sections. -/
theorem satWeight_slowAtEdge (hi : ∀ p : Off Δ, R₁ ≤ (Q₁).rankAt S₁ p) :
    SlowAtEdge Δ (detLine (Z₁).π hK hrK)⁻¹ ((Q₁).logWeight ι₁ hK hrK hN) :=
  (Q₁).edge ι₁ S₁ hK hrK hN (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) hi

#print axioms terminalMetric
#print axioms weightMatch
#print axioms weightEmbedding
#print axioms terminalRead
#print axioms satDensity
#print axioms imageDensity
#print axioms satDensity_slow
#print axioms imageDensity_slow
#print axioms imageDensity_eq
#print axioms satWeight_slowAtEdge
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
