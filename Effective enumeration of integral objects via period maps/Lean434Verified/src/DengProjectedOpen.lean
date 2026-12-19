import DengImageOpenRank
import DengGramProjection
import DengWindowRead

/-! # Projected rank on the good locus of the terminal image

Spread a basis adapted to the contraction inside the ambient bundle.  A
residue-detecting readout preserves its independence, even after passing
through the base-change map. For the window this uses the actual adjacent
quotient, including the extra source projection at the last index.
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.GramImage.OpenRank
open GramTransition TorsionDet BlockRead Higgs.Plucker GradedFrame

variable {Z : SchFT ℂ} {D : Set Z.X} {k r : ℕ}

/-- A change of source by a stalk isomorphism preserves detection of
residues for the measured adjacent quotient. Surjectivity alone would
not suffice for the precomposition. -/
theorem projectedRead_detects (R : GeneralSNC.Descent.System D k)
    {P Q : R.bundle.Sub} (a : P ≤ Q) {C : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    (s : C.Hom (subquotient a)) (p : Off D) (hs : Bijective (s p.val))
    (hf : FaithfulStep R Q.subtype) : Detects (GramBound.projectedRead R a s p) := by
  have hq := quotient_detects R Q.subtype (GradedFrame.project a)
    (ModSh.Sub.inclusion a).range.mkQ_surjective p (hf.detects p)
  let e := LinearEquiv.ofBijective (s p.val) hs
  intro t ht f
  have he := hq (e t) ht (f.comp e.symm.toLinearMap)
  change GramTransition.residue p.val (f (e.symm (e t))) = 0 at he
  rwa [e.symm_apply_apply] at he

variable {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {E K N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B)
    (J : Readout B H) {j : E.Hom N} {v : Fin r → E.Raw} {p : Off D}

/-- The readout can have an extra precomposition, unlike `BlockMetric`.
Generation over the local ring still gives generation after evaluation. -/
theorem Adapted.read_span {S : N.Sub} (hj : j.range = S)
    (h : Adapted j v p.val.val.support) : fibreSpan u J S p = Submodule.span ℂ (Set.range
      (GramBound.columns j u J p (fun i ↦ v i p.val.val.support))) := by
  rw [fibreSpan_eq j u J S hj p]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨t,rfl⟩
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Z.X.𝒪 p.val.val.support)
      (v := fun i ↦ v i p.val.val.support) (x := t)).mp (by rw [h.2.1]; exact Submodule.mem_top)
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun i ↦ p.val.val.evalOs (c i),?_⟩
    change _ = read u p.val (J p) (j p.val.val.support (∑ i, c i • v i p.val.val.support))
    simp only [map_sum, map_smul, map_smulₛₗ]
    rfl
  · rintro _ ⟨i,rfl⟩
    exact ⟨v i p.val.val.support,rfl⟩

/-- Detect residues in the ambient basis; restrict to the adapted summand
only after base change. No fibrewise injectivity of `j` is assumed. -/
theorem Adapted.read_rank (hu : u.IsBC) (hd : Detects (J p)) {S : N.Sub}
    (hj : j.range = S) (h : Adapted j v p.val.val.support) :
    finrank ℂ (fibreSpan u J S p) = r := by
  classical
  rw [h.read_span u J hj]
  obtain ⟨_,_,κ,hκ,b,hb⟩ := h
  let := Fintype.ofFinite κ
  have hi := hd.independent (residue_onto p.val) ((hu p.val).basis b)
  have eq : GramBound.columns j u J p (fun i ↦ v i p.val.val.support) =
      (fun i ↦ J p (((hu p.val).basis b) i)) ∘ Sum.inl := by
    funext i
    rw [Function.comp_apply, IsBC.basis_apply]
    exact congrArg (fun t : N p.val.val.support ↦ J p (u p.val t)) (hb i).symm
  rw [eq, finrank_span_eq_card (hi.comp Sum.inl Sum.inl_injective), Fintype.card_fin]

/-- One set of algebraic columns measures both images on one open. The
only finiteness and injectivity tests here are at the generic point. -/
theorem readout_pair_open [IsIntegral Z.X] (hd : SNC Z.π D) (hu : u.IsBC)
    (hJ : ∀ p : Off D, Detects (J p)) (i : E.Hom K) (m : K.Hom N) (S : N.Sub)
    (hs : (m.comp (saturation i).subtype).range = S)
    (he : E.FTAt (genericPoint Z.X)) (hn : N.FPAt (genericPoint Z.X))
    (hk : (saturation i).mod.FTAt (genericPoint Z.X))
    (hr : genericRank E = r) (hi : Injective ((m.comp i) (genericPoint Z.X))) :
    ∃ U : Set Z.X, GoodOpen D U ∧ (∀ x ∈ U, Surjective (toSaturation i x)) ∧
      ∀ p : Off D, p.val.val.support ∈ U →
        fibreSpan u J (m.comp i).range p = fibreSpan u J S p ∧
        finrank ℂ (fibreSpan u J (m.comp i).range p) = r ∧ finrank ℂ (fibreSpan u J S p) = r := by
  obtain ⟨v,hv⟩ := generic_pair i m he hn hk hr hi
  obtain ⟨U,hU,hl⟩ := good_open hd hv
  refine ⟨U,hU,fun _ hx ↦ (hl _ hx).2.1,fun p hp ↦ ?_⟩
  obtain ⟨a,_,b⟩ := hl _ hp
  have eq := (a.read_span u J rfl (p := p)).trans (b.read_span u J hs (p := p)).symm
  have h := a.read_rank u J hu (hJ p) rfl
  exact ⟨eq,h,eq ▸ h⟩

#print axioms projectedRead_detects
#print axioms Adapted.read_rank
#print axioms readout_pair_open
end Positive.Active.Deng.SatSingular.GramImage.OpenRank

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.SatSingular Deng.BlockRead
  Deng.SatSingular.GramImage Deng.SatSingular.GramImage.OpenRank
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
attribute [local irreducible] generalChart generalSystem
set_option backward.isDefEq.respectTransparency true
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "q₀" => X.r.generalFlag_succ h X.T.B
local notation "𝒮" => X.r.generalSystem h X.T.B
local notation "last₀" => Fin.last (l+1)
section Projection
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1

/-- The actual window source is an isomorphism for nonfinal indices. At
the final index a single test *above* the top suffices on the whole sheet. -/
theorem weightSource_bijective (i : Fin (l+2))
    (h0 : i = last₀ → ∃ x, (𝒞 x).m.rankAtCenter (upper₀) = 0) (y : (Z₁).ratPt) :
    Bijective (X.weightSource h j hb ht i y) := by
  refine ⟨?_, X.weightSource_onto h j hb ht i y⟩
  cases i using Fin.lastCases with
  | last =>
    exact WindowSource.data_injective_last (m := l) (Z := Z₁) (𝒫) (q₀) j (X.weight_le h j)
      (X.weightData h j hb ht) (X.weight_block h j hb ht) y
      (X.weight_above_last_zero h j hb ht (h0 rfl) y)
  | cast i =>
    exact WindowSource.data_injective_cast (m := l) (Z := Z₁) (𝒫) (q₀) j (X.weight_le h j)
      (X.weightData h j hb ht) (X.weight_block h j hb ht) i y

/-- Residue detection for the genuine precomposed window readout. -/
theorem windowRead_detects (i : Fin (l+2))
    (h0 : i = last₀ → ∃ x, (𝒞 x).m.rankAtCenter (upper₀) = 0) (p : Off Δ) :
    Detects (X.windowRead h j hb ht i p) := by
  have hf := MarkedGrading.weightEmbedding_detects (X := X) (h := h) j hb ht i
  exact projectedRead_detects (𝒮) (P := (𝒫) (j + (i.val : ℤ) + 1))
    (Q := (𝒫) (j + (i.val : ℤ))) ((q₀) (j + (i.val : ℤ))) (X.weightSource h j hb ht i)
    p (X.weightSource_bijective h j hb ht i h0 p.val) hf

#print axioms weightSource_bijective
#print axioms windowRead_detects
end Projection

namespace MarkedGrading
variable {X h} {n : ℕ} (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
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
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁
local notation "S₁" => saturation (e₁)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "hI" => ModSh.FP.ft (X.T.lastImage_fp C₁ i₁ hi₁ hL hB)
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)
local notation "W₁" => A.windowMatch hu j hb ht ha c
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)

/-- The actual contraction image and its saturation agree after projection
and have exactly their generic rank on the same dense algebraic open. -/
theorem window_projected_rank_open
    (h0 : (W₁).index = last₀ → ∃ x, (𝒞 x).m.rankAtCenter (upper₀) = 0) :
    ∃ U : Set (Z₁).X, GoodOpen Δ U ∧ (∀ x ∈ U, Surjective (toSaturation j₁ x)) ∧
      ∀ p : Off Δ, p.val.val.support ∈ U →
        fibreSpan (W₁).u (J₁) (e₁).range p = fibreSpan (W₁).u (J₁) S₁ p ∧
        finrank ℂ (fibreSpan (W₁).u (J₁) (e₁).range p) = R₁ ∧
        finrank ℂ (fibreSpan (W₁).u (J₁) S₁ p) = R₁ :=
  readout_pair_open (W₁).u (J₁) (𝒮).snc (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) j₁ (θ₁).ker.subtype S₁
    (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (hI _) ((hN).fp _) (hK _) (r := R₁) rfl
    (((θ₁).ker.subtype_injective _).comp (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _))

#print axioms window_projected_rank_open
end MarkedGrading
end Positive.Active.SelectedFrame.SectionModel
end
