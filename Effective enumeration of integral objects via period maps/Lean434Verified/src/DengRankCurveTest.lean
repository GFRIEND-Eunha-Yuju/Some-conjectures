import DengRankSurface
import DengStratumWindow

/-! # Intrinsic tests on the original boundary curves of a surface window

The line tested numerically is the saturated determinant, **not** its dual:
its degree on each curve must be nonpositive. A single large twist and a
single larger exponent, chosen independently of the determinant, suffice
for a test by sections on all the original labels. No section on a label
is required to extend to the surface. In particular degree zero does not
require effectivity of an untwisted power.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular

section Curve
variable {C : Scheme.{0}} (π : C ⟶ Sp ℂ) [IsProjective π] [IsIntegral C]
  (dim : topologicalKrullDim C = 1) {L T H : C.Line} {m : ℕ}
include π dim

private theorem nonneg_of_eff_curve (he : Eff L) : 0 ≤ degree L := by
  obtain ⟨s,hs,x,hx⟩ := he
  rw [degree_eq_zeros π dim hs (fun h ↦ hx.ne_zero (congrFun h x))]
  exact Int.natCast_nonneg _

/-- One section with a strict integral degree margin rules out positive
slope. The twist need not be ample and may depend on the curve. -/
theorem degree_nonpos_of_twisted_section (hm : degree T < (m : ℤ)) (he : QEff (T / L ^ m)) :
    degree L ≤ 0 := by
  obtain ⟨r,hr,he⟩ := he
  have hne := nonneg_of_eff_curve π dim he
  rw [Higgs.curve_degree_pow π dim] at hne
  have hpos : 0 < (r : ℤ) := by exact_mod_cast hr
  have h : 0 ≤ degree (T / L ^ m) := nonneg_of_mul_nonneg_right hne hpos
  have e := degree_mul π dim (T / L ^ m) (L ^ m)
  rw [div_mul_cancel,Higgs.curve_degree_pow π dim] at e
  by_contra! hp
  have := mul_le_mul_of_nonneg_left (show 1 ≤ degree L by omega) (Int.natCast_nonneg m)
  omega

/-- Exact for integral projective curves, including degree zero and singular curves. -/
theorem approximable_dual_iff_degree_nonpos : Approximable L⁻¹ ↔ degree L ≤ 0 := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  constructor
  · intro h
    obtain ⟨B,hB⟩ := IsProjective.exists_isVeryAmple π
    let n := (degree B).toNat + 1
    have hq := (h.big_mul_pow (ample_of_very hB).big n).qEff
    rw [inv_pow,← div_eq_mul_inv] at hq
    exact degree_nonpos_of_twisted_section π dim (T := B) (m := n) (by unfold n; omega) hq
  · intro h
    obtain ⟨B,hB⟩ := Higgs.curve_threshold π dim
    refine Approximable.of_cofinal_twist (T := B) fun n ↦
      ⟨n,le_rfl,approximable_of_qEff (Eff.qEff (hB _ ?_))⟩
    rw [inv_pow,← div_eq_mul_inv]
    have e := degree_mul π dim (B / L ^ n) (L ^ n)
    rw [div_mul_cancel,Higgs.curve_degree_pow π dim] at e
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h
    omega

/-- Fix any ample line. Above its threshold, *every* exponent strictly
larger than the cost in degree gives an exact one-section test for all `L`. -/
theorem eventually_curve_section_test (hH : H.IsAmple) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, degree (H ^ k) < (m : ℤ) → ∀ L : C.Line,
      degree L ≤ 0 ↔ Eff (H ^ k / L ^ m) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨B,hB⟩ := Higgs.curve_threshold π dim
  filter_upwards [hH.big.eventually_eff_div B] with k hk
  intro m hm L
  refine ⟨fun hl ↦ hB _ ?_,fun he ↦ degree_nonpos_of_twisted_section π dim hm he.qEff⟩
  have h := nonneg_of_eff_curve π dim hk
  have e := degree_mul π dim (H ^ k / B) B
  rw [div_mul_cancel] at e
  have f := degree_mul π dim (H ^ k / L ^ m) (L ^ m)
  rw [div_mul_cancel,Higgs.curve_degree_pow π dim L m] at f
  have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hl
  omega

end Curve

#print axioms degree_nonpos_of_twisted_section
#print axioms approximable_dual_iff_degree_nonpos
#print axioms eventually_curve_section_test

section Labels
variable {Z : SchFT ℂ} [IsIntegral Z.X] [IsProjective Z.π]
  {ι : Type} {I : ι → Z.X.IdealSheafData} {D : Set Z.X}
  (dim : topologicalKrullDim Z.X ≤ 2) (hI : Z.π.SNC I)
  (hir : ∀ a, IsIrreducible ((I a).support : Set Z.X))

omit [IsIntegral Z.X] [IsProjective Z.π] in
include hI hir in
private theorem label_integral (a : ι) : IsIntegral (I a).subscheme := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_,hI.reduced_label a⟩
  rw [(I a).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff,
    ← isIrreducible_iff_irreducibleSpace, Scheme.IdealSheafData.range_subschemeι]
  exact hir a

omit [IsProjective Z.π] in
include dim hI hir in
private theorem label_curve (a : ι) (hp : 0 < topologicalKrullDim (I a).subscheme) :
    topologicalKrullDim (I a).subscheme = 1 ∧ ((I a).support : Set Z.X).Infinite := by
  let e := (I a).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  have he := IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
  change topologicalKrullDim (I a).subscheme = topologicalKrullDim ↥(Set.range (I a).subschemeι) at he
  rw [Scheme.IdealSheafData.range_subschemeι] at he
  have hd := stratum_dim_le_one_of_surface (Z := Z) dim (I a).support.isClosed (hir a)
    (hI.isCartier a).dense_compl.nonempty
  refine ⟨le_antisymm (he.le.trans hd) ((WithBot.one_le_iff_pos _).mpr hp),?_⟩
  exact (infinite_iff_stratum_dim_pos (Z := Z) (I a).support.isClosed).mpr (he ▸ hp)

include dim hI hir in
/-- Testing the original labels is equivalent to testing all integral
positive-dimensional boundary strata. Only the integer degrees remain. -/
theorem surface_strata_iff_degree (hD : ∀ x, x ∈ D ↔ ∃ a, x ∈ (I a).support) (L : Z.X.Line) :
    (∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L⁻¹)) ↔
    (∀ a, 0 < topologicalKrullDim (I a).subscheme → degree ((I a).subschemeι.lineMap L) ≤ 0) := by
  have eq (a : ι) (hp : 0 < topologicalKrullDim (I a).subscheme) :
      Approximable ((I a).subschemeι.lineMap L⁻¹) ↔ degree ((I a).subschemeι.lineMap L) ≤ 0 := by
    have := label_integral hI hir a
    have := IsProjective.of_isClosedImmersion (I a).subschemeι
    have := IsProjective.comp (I a).subschemeι Z.π
    rw [map_inv]
    exact approximable_dual_iff_degree_nonpos ((I a).subschemeι ≫ Z.π) (label_curve dim hI hir a hp).1
  constructor
  · intro h a hp
    have := hI.reduced_label a
    have he : boundaryIdeal ((I a).support : Set Z.X) = I a := by
      have hcl : (⟨closure ((I a).support : Set Z.X),isClosed_closure⟩ : TopologicalSpace.Closeds Z.X) =
          (I a).support := SetLike.coe_injective (I a).support.isClosed.closure_eq
      exact (congrArg Scheme.IdealSheafData.vanishingIdeal hcl).trans
        (I a).vanishingIdeal_support_of_reduced
    have ha := h _ (I a).support.isClosed (hir a) (fun x hx ↦ (hD x).mpr ⟨a,hx⟩)
      (label_curve dim hI hir a hp).2
    rw [he] at ha
    exact (eq a hp).mp ha
  · exact fun h _ hk hi hs hinf ↦ surface_stratum_of_labels (Z := Z) dim hI hir hD
      (fun a hp ↦ (eq a hp).mpr (h a hp)) hk hi hs hinf

#print axioms surface_strata_iff_degree

omit [IsProjective Z.π] in
include dim hI hir in
/-- A nonzero intrinsic section can be read at a complex point *on* the
label away from any prescribed closed codimension-two locus, in particular
the saturated `rankBad`. This is not a point of the open period domain. -/
theorem label_section_off_codim_two (a : ι) (hp : 0 < topologicalKrullDim (I a).subscheme)
    {B : Set Z.X} (hc : IsClosed B) (hcod : ∀ x ∈ B, 1 < Order.coheight x)
    {T : (I a).subscheme.Line} (he : Eff T) :
    ∃ s : (I a).subscheme.Raw, T.Reg s ∧ ∃ p : (onComponent (Z := Z) (I a)).ratPt,
      (I a).subschemeι p.val.support ∉ B ∧ IsUnit (s p.val.support) := by
  have := label_integral hI hir a
  have hf := GramImage.OpenRank.finite_of_codim_two_surface (Z := Z) dim hc hcod
  have hn : ¬ Set.range (I a).subschemeι ⊆ B := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact fun hs ↦ (label_curve dim hI hir a hp).2 (hf.subset hs)
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Set.not_subset.mp hn
  obtain ⟨s,hs,x,hx⟩ := he
  let U : Set (I a).subscheme := (I a).subschemeι ⁻¹' Bᶜ
  have hu : IsOpen U := hc.isOpen_compl.preimage (I a).subschemeι.continuous
  have hv := ((I a).subscheme.unitOpen s).isOpen
  have hn' : (U ∩ (I a).subscheme.unitOpen s).Nonempty := by
    refine ⟨genericPoint _,?_,?_⟩
    · exact (genericPoint_specializes y).mem_open hu hy
    · exact (genericPoint_specializes x).mem_open hv (hs.mem_unitOpen.mpr hx)
  obtain ⟨p,hp',hu'⟩ := SFT.exists_ratPt_mem (X := onComponent (Z := Z) (I a)) hn'
    (hu.inter hv).isLocallyClosed
  exact ⟨s,hs,p,hp',hs.mem_unitOpen.mp hu'⟩

include dim hI hir in
/-- Uniform in the line being tested: choose `k`, then `m`, *before*
choosing the determinant. Only one intrinsic section space per curve is
needed, with the same two integers for all positive-dimensional labels. -/
theorem eventually_surface_hd_test [Finite ι] {H : Z.X.Line} (hH : H.IsAmple) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ L : Z.X.Line,
      (∀ a, 0 < topologicalKrullDim (I a).subscheme → degree ((I a).subschemeι.lineMap L) ≤ 0) ↔
      (∀ a, 0 < topologicalKrullDim (I a).subscheme →
        0 < hd ((I a).subschemeι ≫ Z.π) ((I a).subschemeι.lineMap (H ^ k / L ^ m))) := by
  have ht (a : ι) : ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ L : Z.X.Line,
      0 < topologicalKrullDim (I a).subscheme →
      (degree ((I a).subschemeι.lineMap L) ≤ 0 ↔
        0 < hd ((I a).subschemeι ≫ Z.π) ((I a).subschemeι.lineMap (H ^ k / L ^ m))) := by
    by_cases hp : 0 < topologicalKrullDim (I a).subscheme
    · have := label_integral hI hir a
      have := IsProjective.of_isClosedImmersion (I a).subschemeι
      have := IsProjective.comp (I a).subschemeι Z.π
      have ht := eventually_curve_section_test ((I a).subschemeι ≫ Z.π)
        (label_curve dim hI hir a hp).1 (hH.pull_affine (I a).subschemeι)
      filter_upwards [ht] with k hk
      filter_upwards [eventually_gt_atTop (degree ((I a).subschemeι.lineMap H ^ k)).toNat] with m hm
      intro L _
      rw [← eff_iff_hd, map_div, map_pow, map_pow]
      exact hk m (by omega) _
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ h ↦ (hp h).elim
  filter_upwards [eventually_all.mpr ht] with k hk
  filter_upwards [eventually_all.mpr hk] with m hm
  exact fun L ↦ ⟨fun h a hp ↦ (hm a L hp).mp (h a hp),fun h a hp ↦ (hm a L hp).mpr (h a hp)⟩

#print axioms label_section_off_codim_two
#print axioms eventually_surface_hd_test

private theorem hom_of_curve_section {X : Scheme.{0}} {A B : X.Line} (he : Eff (B / A)) :
    ∃ f : A.toMod.Hom B.toMod, f ≠ 0 := by
  obtain ⟨s,hs,x,hx⟩ := he
  rw [div_eq_mul_inv,mul_comm] at hs
  have ht : B.toMod.TwRegOn A⁻¹ Set.univ s := fun y _ ↦ hs y
  let f := ModSh.homOfLine (M := B.toMod) (L := A) s ht
  refine ⟨f,fun hz ↦ hx.ne_zero ?_⟩
  have eq := congrArg (fun g : A.toMod.Hom B.toMod ↦ g x (1 : X.Os x)) hz
  change (1 : X.Os x) • s x = 0 at eq
  rwa [one_smul] at eq

include dim hI hir in
/-- A finite certificate with no asymptotic quantifier: one ambient line
and one power, but the maps themselves only live on the individual curves.
The strict margin makes the reverse direction valid even for a nonample `T`. -/
theorem surface_degree_iff_bounded_maps [Finite ι] (L : Z.X.Line) :
    (∀ a, 0 < topologicalKrullDim (I a).subscheme → degree ((I a).subschemeι.lineMap L) ≤ 0) ↔
    ∃ (T : Z.X.Line) (m : ℕ), 0 < m ∧ ∀ a, 0 < topologicalKrullDim (I a).subscheme →
      degree ((I a).subschemeι.lineMap T) < (m : ℤ) ∧
      ∃ f : ((I a).subschemeι.lineMap L ^ m).toMod.Hom ((I a).subschemeι.lineMap T).toMod,
        f ≠ 0 := by
  constructor
  · intro h
    obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
    obtain ⟨k,hk⟩ := (eventually_surface_hd_test dim hI hir (ample_of_very hH)).exists
    have hb : ∀ᶠ m : ℕ in atTop, ∀ a, degree ((I a).subschemeι.lineMap (H ^ k)) < (m : ℤ) := by
      apply eventually_all.mpr
      intro a
      filter_upwards [eventually_gt_atTop (degree ((I a).subschemeι.lineMap (H ^ k))).toNat]
        with m hm
      omega
    obtain ⟨m,hm,hm',ht⟩ := ((eventually_gt_atTop 0).and (hb.and hk)).exists
    refine ⟨H ^ k,m,hm,fun a hp ↦ ⟨hm' a,?_⟩⟩
    have := label_integral hI hir a
    have := IsProjective.of_isClosedImmersion (I a).subschemeι
    have := IsProjective.comp (I a).subschemeι Z.π
    have he := (eff_iff_hd ((I a).subschemeι ≫ Z.π)).mpr ((ht L).mp h a hp)
    rw [map_div,map_pow _ L] at he
    exact hom_of_curve_section he
  · rintro ⟨T,m,_,ht⟩ a hp
    have := label_integral hI hir a
    have := IsProjective.of_isClosedImmersion (I a).subschemeι
    have := IsProjective.comp (I a).subschemeι Z.π
    obtain ⟨hm,f,hf⟩ := ht a hp
    exact degree_nonpos_of_twisted_section ((I a).subschemeι ≫ Z.π) (label_curve dim hI hir a hp).1
      hm (LogDifferential.eff_of_hom f hf).qEff

#print axioms surface_degree_iff_bounded_maps
end Labels
end Positive.Active.Deng.SatSingular

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

open Deng.KernelSym Deng.SatPositive Kahler
local notation "W₁" => A.windowMatch hu j hb ht ha c
open Deng.SatSingular.GramImage.OpenRank
attribute [local irreducible] generalChart generalSystem
local notation "last₀" => Fin.last (l+1)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
local notation "J₁" => X.T.B.boundary.J
set_option maxHeartbeats 4500000

/-- Exactly the original boundary degrees obstruct a common generating
twist. No condition on the auxiliary Cartier divisor is present. -/
theorem window_sat_generated_iff_degree
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (D₁)⁻¹ ^ m).GloballyGenerated) ↔
    (∀ a : Fin X.T.B.boundary.n, 0 < topologicalKrullDim (J₁ a).subscheme → Numerical.degree ((J₁ a).subschemeι.lineMap D₁) ≤ 0) := by
  have hi : (Z₁).π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  have he : ∀ x, x ∈ Δ ↔ ∃ a, x ∈ (J₁ a).support := by
    rw [← complement_of_square X.T.B.square]
    exact X.T.B.boundary.support
  exact (A.window_sat_generated_surface_iff hu j hb ht ha c hj h0 dim).trans
    (surface_strata_iff_degree (Z := Z₁) dim hi X.T.B.boundary.irred he D₁)

/-- The canonical cut follows from finitely many integer comparisons, one
per original boundary curve. The sign is for `lastSatDet` itself. -/
theorem cut_of_window_surface_degree
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    (hd : ∀ a : Fin X.T.B.boundary.n, 0 < topologicalKrullDim (J₁ a).subscheme → Numerical.degree ((J₁ a).subschemeι.lineMap D₁) ≤ 0) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  apply A.cut_of_window_surface hu j hb ht ha c hj h0 dim
  exact (A.window_sat_generated_surface_iff hu j hb ht ha c hj h0 dim).mp
    ((A.window_sat_generated_iff_degree hu j hb ht ha c hj h0 dim).mpr hd)

/-- A single nonzero sheaf map on each original curve suffices. The gap
`deg(T|C) < m` is essential; a map with arbitrary twist is not a test. -/
theorem cut_of_window_surface_maps
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    {T : (Z₁).X.Line} {m : ℕ} (hm : 0 < m)
    (hmap : ∀ a : Fin X.T.B.boundary.n, 0 < topologicalKrullDim (J₁ a).subscheme →
      Numerical.degree ((J₁ a).subschemeι.lineMap T) < (m : ℤ) ∧
      ∃ f : ((J₁ a).subschemeι.lineMap D₁ ^ m).toMod.Hom ((J₁ a).subschemeι.lineMap T).toMod,
        f ≠ 0) : CanonicalCut X.T.B.Z (pullLine X.j) := by
  have hi : (Z₁).π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  exact A.cut_of_window_surface_degree hu j hb ht ha c hj h0 dim
    ((surface_degree_iff_bounded_maps (Z := Z₁) dim hi X.T.B.boundary.irred D₁).mpr ⟨T,m,hm,hmap⟩)

#print axioms window_sat_generated_iff_degree
#print axioms cut_of_window_surface_degree
#print axioms cut_of_window_surface_maps
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
