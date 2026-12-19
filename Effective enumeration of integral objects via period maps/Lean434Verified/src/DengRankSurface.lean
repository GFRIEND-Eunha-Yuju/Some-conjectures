import DengRankBad

/-! # Divisorial good points and finiteness of the saturated rank-drop locus

A closed subset of codimension at least two on a surface has finitely many
scheme points. In arbitrary dimension, a divisorial generic point gives a
neighbourhood of exact projected rank. Intersecting there with the original
open sheet and taking complex points works even on a prescribed subvariety.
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.GramImage.OpenRank
open GramTransition TorsionDet BlockRead Higgs.Plucker
open TopologicalSpace

/-- Finiteness of the points, not just of the irreducible components. -/
theorem finite_of_codim_two_surface {Z : SchFT ℂ} {T : Set Z.X}
    (dim : topologicalKrullDim Z.X ≤ 2) (hc : IsClosed T)
    (hcod : ∀ x ∈ T, 1 < Order.coheight x) : T.Finite := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  obtain ⟨𝒞,hf,hc',hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [he]
  refine hf.sUnion fun K hK ↦ Set.not_infinite.mp fun hinf ↦ ?_
  have hg := (hi K hK).isGenericPoint_genericPoint (hc' K hK)
  have hm : (hi K hK).genericPoint ∈ T := by
    rw [he]; exact Set.mem_sUnion.mpr ⟨K,hK,hg.mem⟩
  exact (hcod _ hm).not_ge (coheight_surface dim (by rw [hg.def]; exact hinf))

section Projected
variable {Z : SchFT ℂ} {D : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {E N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    [IsIntegral Z.X] [Smooth Z.π]

/-- Every nonempty relatively open part of `K` contains a complex point
of exact saturated rank off `D` and outside the closed rank-drop locus.
Exactness comes from the adapted neighbourhood, not from the negation
of a strict rank drop. -/
theorem saturated_good_in_open_of_coheight (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (j : E.Hom N) (hN : N.VB) {r : ℕ} (hr : genericRank (saturation j).mod = r)
    (hD : IsClosed D) {K : Set Z.X} (hK : IsClosed K) (hi : IsIrreducible K)
    (hco : Order.coheight hi.genericPoint ≤ 1) (hn : ¬ K ⊆ D)
    {V : Set Z.X} (hV : IsOpen V) (hmeet : (K ∩ V).Nonempty) :
    ∃ p : Off D, p.val.val.support ∈ K ∩ V ∧ p.val.val.support ∉ rankBad u J (saturation j) r ∧
      finrank ℂ (fibreSpan u J (saturation j) p) = r := by
  have hg := hi.isGenericPoint_genericPoint hK
  obtain ⟨U,hU,hx,hrank⟩ := saturated_read_rank_near u J hu hJ j hN hi.genericPoint hco
  have hd : hi.genericPoint ∈ Dᶜ := fun h ↦ hn ((hg.mem_closed_set_iff hD).mp h)
  have hb : hi.genericPoint ∉ rankBad u J (saturation j) r :=
    fun h ↦ (saturated_rankBad_codim u J hu hJ j hN hr _ h).not_ge hco
  have hc : IsClosed (rankBad u J (saturation j) r) := isClosed_closure
  have ho := (hU.inter hD.isOpen_compl).inter hc.isOpen_compl
  obtain ⟨z,hz,⟨hzU,hzD⟩,hzB⟩ := SFT.exists_ratPt_mem (X := Z)
    (Z := (K ∩ V) ∩ ((U ∩ Dᶜ) ∩ (rankBad u J (saturation j) r)ᶜ))
    ⟨_,⟨hg.mem,(hg.mem_open_set_iff hV).mpr hmeet⟩,⟨hx,hd⟩,hb⟩
    ((hK.isLocallyClosed.inter hV.isLocallyClosed).inter ho.isLocallyClosed)
  exact ⟨⟨z,hzD⟩,hz,hzB,(hrank ⟨z,hzD⟩ hzU).trans hr⟩

#print axioms finite_of_codim_two_surface
#print axioms saturated_good_in_open_of_coheight
end Projected

/-- Pass from good points on relative opens to the sharp existence criterion. -/
private theorem off_good_iff {Z : SchFT ℂ} {D K : Set Z.X} {P : Off D → Prop}
    (hne : K.Nonempty) (h : ¬ K ⊆ D → ∀ {V : Set Z.X}, IsOpen V → (K ∩ V).Nonempty →
      ∃ p : Off D, p.val.val.support ∈ K ∩ V ∧ P p) :
    (∃ p : Off D, p.val.val.support ∈ K ∧ P p) ↔ ¬ K ⊆ D := by
  constructor
  · rintro ⟨p,hp,_⟩ hs
    exact p.property (hs hp)
  · intro hn
    obtain ⟨x,hx⟩ := hne
    obtain ⟨p,hp,hgood⟩ := h hn isOpen_univ ⟨x,hx,Set.mem_univ _⟩
    exact ⟨p,hp.1,hgood⟩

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
local notation "last₀" => Fin.last (l+1)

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
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)
local notation "W₁" => A.windowMatch hu j hb ht ha c
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)

/-- The closure in the entire sheet of the actual saturated rank drops is
finite on a surface. The boundary itself is not adjoined to this closure. -/
theorem window_rankBad_finite
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2) : (rankBad (W₁).u (J₁) S₁ R₁).Finite :=
  finite_of_codim_two_surface (Z := Z₁) (T := rankBad (W₁).u (J₁) S₁ R₁) dim isClosed_closure
    (A.window_rankBad_codim hu j hb ht ha c h0)

/-- No infinitude can be supported on the bad locus, even without
closedness or irreducibility of `K` and even for `K` in the boundary. -/
theorem window_not_subset_rankBad_surface
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2) {K : Set (Z₁).X} (hinf : K.Infinite) :
    ¬ K ⊆ rankBad (W₁).u (J₁) S₁ R₁ :=
  fun hs ↦ hinf ((A.window_rankBad_finite hu j hb ht ha c h0 dim).subset hs)

/-- No divisorial subvariety is lost, in any dimension. This assertion
also applies to divisors lying in the original boundary. -/
theorem window_not_subset_rankBad_of_coheight
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    {K : Set (Z₁).X} (hK : IsClosed K) (hi : IsIrreducible K)
    (hco : Order.coheight hi.genericPoint ≤ 1) : ¬ K ⊆ rankBad (W₁).u (J₁) S₁ R₁ :=
  fun hs ↦ (A.window_rankBad_codim hu j hb ht ha c h0 hi.genericPoint
    (hs (hi.isGenericPoint_genericPoint hK).mem)).not_ge hco

/-- The genuine window has a good complex point in every nonempty
relative open of `K`. The only boundary used to form `Off` is the
complement of the original sheet map; `V` is chosen independently. -/
theorem window_good_in_open_of_coheight
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    {K : Set (Z₁).X} (hK : IsClosed K) (hi : IsIrreducible K)
    (hco : Order.coheight hi.genericPoint ≤ 1) (hn : ¬ K ⊆ Δ)
    {V : Set (Z₁).X} (hV : IsOpen V) (hmeet : (K ∩ V).Nonempty) :
    ∃ p : Off Δ, p.val.val.support ∈ K ∩ V ∧ p.val.val.support ∉ rankBad (W₁).u (J₁) S₁ R₁ ∧
      finrank ℂ (fibreSpan (W₁).u (J₁) S₁ p) = R₁ := by
  have hr : genericRank (S₁).mod = R₁ := saturation_rank (e₁)
    (((θ₁).ker.subtype_injective _).comp (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _))
  exact saturated_good_in_open_of_coheight (W₁).u (J₁) (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) (e₁) (hN) hr
    (X.r.generalSystem h X.T.B).snc.isClosed hK hi hco hn hV hmeet

/-- For codimension at most one, noncontainment in the original boundary
is precisely the condition for a good point. No avoidance of an auxiliary
Cartier divisor is required. -/
theorem window_exists_good_iff_of_coheight
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    {K : Set (Z₁).X} (hK : IsClosed K) (hi : IsIrreducible K)
    (hco : Order.coheight hi.genericPoint ≤ 1) :
    (∃ p : Off Δ, p.val.val.support ∈ K ∧ p.val.val.support ∉ rankBad (W₁).u (J₁) S₁ R₁ ∧
      finrank ℂ (fibreSpan (W₁).u (J₁) S₁ p) = R₁) ↔ ¬ K ⊆ Δ :=
  off_good_iff (Z := Z₁) (D := Δ) (K := K) hi.nonempty
    (fun hn {_} hV hmeet ↦ A.window_good_in_open_of_coheight hu j hb ht ha c h0
      hK hi hco hn hV hmeet)

/-- On a surface every infinite closed irreducible `K` not contained in
`Δ` meets the exact-rank locus on the original complex open sheet. -/
theorem window_exists_good_surface
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2) {K : Set (Z₁).X}
    (hK : IsClosed K) (hi : IsIrreducible K) (hinf : K.Infinite) (hn : ¬ K ⊆ Δ) :
    ∃ p : Off Δ, p.val.val.support ∈ K ∧ p.val.val.support ∉ rankBad (W₁).u (J₁) S₁ R₁ ∧
      finrank ℂ (fibreSpan (W₁).u (J₁) S₁ p) = R₁ := by
  have hco : Order.coheight hi.genericPoint ≤ 1 := coheight_surface dim
    (by rw [(hi.isGenericPoint_genericPoint hK).def]; exact hinf)
  exact (A.window_exists_good_iff_of_coheight hu j hb ht ha c h0 hK hi hco).mpr hn

#print axioms window_rankBad_finite
#print axioms window_not_subset_rankBad_surface
#print axioms window_not_subset_rankBad_of_coheight
#print axioms window_good_in_open_of_coheight
#print axioms window_exists_good_iff_of_coheight
#print axioms window_exists_good_surface
end MarkedGrading
end Positive.Active.SelectedFrame.SectionModel
end
