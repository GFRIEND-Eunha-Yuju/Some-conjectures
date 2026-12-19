import GenusInterval40
import DengKernelStrata

/-!
# Algebraization through a contraction missing one direction

The test below concerns residue fibres of the actual analytic map. There is
no chosen quotient line, lift of that line, or algebraic model for the lower
block. A cyclic quotient which is nonzero on the interior has no relations:
every regular coefficient of a relation vanishes there, hence also at the
boundary. This gives a line *bundle*, even at a crossing. The image first
acquires a model from the upper block, from a minor into the lower block,
or from its own rank being one. Only then is projective comparison used
to lift generators across the possibly nonsplit extension.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Positive.Active.Deng.AlgebraicBlocks Positive.Active.Deng.BlockRead
open Positive.Active.Deng.AlgebraicBlocks.FinitePresent
open Positive.Active.Deng.AlgebraicBlocks.VBAlgebraize
open Positive.Active.Deng.GradedFrame
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.SelectedFrame.SectionModel.VBHigher
variable {Y : SchFT ℂ} {D : Set Y.X}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "φ" => Y.π.anHolMap cxPt
variable {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- At most one more vector is needed modulo the maximal ideal. In particular
that vector need not be the value of any global section. -/
def FibreCorankLEOne (b : F.Hom G) (x : Y.ratPt) : Prop :=
  ∃ v : G x, ⊤ ≤ (LinearMap.range (b x) ⊔ Submodule.span (𝓐 x) {v}) ⊔
    IsLocalRing.maximalIdeal (𝓐 x) • (⊤ : Submodule (𝓐 x) (G x))

/-- A residue test gives a cyclic *stalk*, without any assertion of flatness. -/
theorem FibreCorankLEOne.cyclic {b : F.Hom G} {x : Y.ratPt}
    (h : FibreCorankLEOne b x) (hg : G.FTAt x) :
    ∃ v : b.range.quotient x, Submodule.span (𝓐 x) {v} = ⊤ := by
  obtain ⟨v,hv⟩ := h
  have hm := Submodule.le_of_le_smul_of_le_jacobson_bot hg.finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (𝓐 x)) bot_ne_top).ge hv
  refine ⟨b.range.mkQ x v, top_unique fun z _ ↦ ?_⟩
  obtain ⟨t,rfl⟩ := b.range.mkQ_surjective x z
  obtain ⟨w,hw,s,hs,rfl⟩ := Submodule.mem_sup.mp
    (hm (show t ∈ (⊤ : Submodule (𝓐 x) (G x)) from Submodule.mem_top))
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hz : b.range.mkQ x w = 0 := (Submodule.Quotient.mk_eq_zero (b.range x)).mpr hw
  rw [map_add,hz,zero_add,map_smul]
  exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩

/-- A locally cyclic analytic module, nonzero off the divisor, is a line.
Nonvanishing on an interior dense set is essential: otherwise a torsion
quotient supported on the divisor could pass the cyclicity test. -/
theorem line_of_cyclic_interior (hD : SNC Y.π D) (hg : G.FT)
    (hc : ∀ x, ∃ v : G x, Submodule.span (𝓐 x) {v} = ⊤)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → Nontrivial (G x)) :
    ∃ L : HolLine Y.ratPt, Nonempty (L.toMod.Equiv G) := by
  apply ModSh.exists_lineBundle_iff.mpr
  intro x
  obtain ⟨v,hv⟩ := hc x
  obtain ⟨s,hs,es⟩ := G.exists_regAt v
  have he := (hg x).eventually_span (s := fun _ : Unit ↦ s)
    (fun _ ↦ hs) (by rw [Set.range_const,es,hv])
  refine ModSh.freeAt_iff_basis.mpr ⟨fun _ ↦ s, fun _ ↦ hs, ?_⟩
  filter_upwards [he.eventually_nhds,hs.eventually] with y hy hsy
  have hi : LinearIndependent (𝓐 y) (fun _ : Unit ↦ s y) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hzero : c j • s y = 0 := by simpa using hc
    obtain ⟨a,ha,ea⟩ := (𝓐).exists_regAt (c j)
    have hz : (a • s) y = (0 : G.Raw) y := by
      change a y • s y = 0
      rwa [ea]
    have hr := (ha.smul hsy).eventuallyEq (G.regAt_zero y) hz
    rw [← ea]
    apply LocalMatrix.coeff_zero hD ha
    filter_upwards [hr,hy] with z hz' hspan hd
    by_contra hne
    have hu := isUnit_of_map_unit (fibreEval z) _ (isUnit_iff_ne_zero.mpr hne)
    have hs0 : s z = 0 := hu.smul_eq_zero.mp hz'
    have := hn z hd
    rw [Set.range_const,hs0,Submodule.span_zero_singleton] at hspan
    exact bot_ne_top hspan
  exact ⟨Basis.mk hi hy.self_of_nhds.ge,fun _ ↦ Basis.mk_apply _ _ _⟩

/-- A corank drop to zero is not required on any open chart. Only cyclicity
is tested at the boundary; non-surjectivity is tested in the interior. -/
theorem quotient_line_of_corank (hD : SNC Y.π D) (b : F.Hom G) (hg : G.FT)
    (hc : ∀ x, FibreCorankLEOne b x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto b x) :
    ∃ L : HolLine Y.ratPt, Nonempty (L.toMod.Equiv b.range.quotient) := by
  refine line_of_cyclic_interior hD (hg.of_surjective b.range.mkQ b.range.mkQ_surjective)
    (fun x ↦ (hc x).cyclic (hg x)) ?_
  intro x hx
  by_contra! h
  apply hn x hx
  apply le_sup_of_le_left
  intro v _
  exact (Submodule.Quotient.mk_eq_zero (b.range x)).mp
    (show b.range.mkQ x v = 0 from Subsingleton.elim _ _)

open private split_bases from DengKernelStrata

/-- Split at one stalk, then spread the adapted basis analytically. Even
finite type of the subsheaf follows from the two bundles. -/
private theorem subbundle_ranks (P : G.Sub) (hg : G.VB) (hq : P.quotient.VB)
    (x : Y.ratPt) : ∃ r d : ℕ, P.mod.FreeAt x (Fin r) ∧ P.quotient.FreeAt x (Fin d) ∧
      finrank (𝓐 x) (G x) = r + d := by
  have ht := kernel_ft hg hq P.mkQ P.mkQ_surjective
  rw [ModSh.Sub.ker_mkQ] at ht
  have := (hg x).free
  have := (hg x).finite
  have := (hq x).free
  let q := P.mkQ x
  obtain ⟨g,hg'⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (P.mkQ_surjective x))
  let f := LinearMap.id - g.comp q
  have hf' (v : G x) : f v ∈ P x := by
    apply (Submodule.Quotient.mk_eq_zero (P x)).mp
    change q (v - g (q v)) = 0
    rw [map_sub,show q (g (q v)) = q v from DFunLike.congr_fun hg' _,sub_self]
  let p := f.codRestrict (P x) hf'
  have hp : p.comp (P x).subtype = LinearMap.id := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    have hz : q v.val = 0 := (Submodule.Quotient.mk_eq_zero (P x)).mpr v.property
    change v.val - g (q v.val) = v.val
    rw [hz,map_zero,sub_zero]
  obtain ⟨r,d,u,v,hu⟩ := split_bases (P x) p hp
  obtain ⟨A,hx,_⟩ := exists_of_spanning P.subtype (ht x) (hg.fp x) u u.span_eq v hu
  have hu' : P.mod.FreeOn A.U (Fin r) := ModSh.freeOn_iff_basis.mpr ⟨A.u,A.ru,A.upper⟩
  refine ⟨r,d,⟨A.U,A.op.mem_nhds hx,hu'⟩,?_,?_⟩
  · have h := A.freeAt hx
    rw [Positive.Active.Deng.GradedFrame.grade,ModSh.Sub.range_subtype] at h
    exact h
  · simpa using finrank_eq_card_basis v

/-- No local freeness or finite generation of the source is necessary. -/
theorem range_vb_of_quotient (b : F.Hom G) (hg : G.VB)
    (hq : b.range.quotient.VB) : b.range.mod.VB := by
  intro x
  obtain ⟨_,_,hf,_⟩ := subbundle_ranks b.range hg hq x
  exact hf.vbAt

private theorem sub_exact (P : G.Sub) : ModSh.ShortExact P.subtype P.mkQ := by
  refine ⟨P.subtype_injective,fun x ↦ ?_,P.mkQ_surjective⟩
  rw [LinearMap.exact_iff,← ModSh.Hom.ker_stalk,ModSh.Sub.ker_mkQ,
    ← ModSh.Hom.range_stalk,ModSh.Sub.range_subtype]

section Comparison
variable [IsProjective Y.π] [Smooth Y.π]

/-- First identify the *actual* image as a subbundle. Only its generation
remains to be supplied, by one of the two neighbours. -/
private theorem generated_via_image (hD : SNC Y.π D) (b : F.Hom G) (hg : G.VB)
    (hc : ∀ x, FibreCorankLEOne b x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto b x)
    (hs : b.range.mod.VB → ∀ x, lineSpan b.range.mod x = ⊤) :
    ∃ L : HolLine Y.ratPt, (G.twist L).Generated := by
  obtain ⟨L,⟨e⟩⟩ := quotient_line_of_corank hD b hg.ft hc hn
  let B := (holLine (Y := Y) L).transport e
  have hi := range_vb_of_quotient b hg (B.bc.vb B.vb)
  obtain ⟨P⟩ := (presentation_iff_lineSpan hi).mpr (hs hi)
  exact extension_generated (P.realize hi) B (sub_exact b.range)

/-- The image is generated by the original columns. GAGA and Serre
vanishing are used only for the image after it has been presented, and for
the quotient line, not for the unknown middle bundle. -/
theorem generated_of_corank (hD : SNC Y.π D) (b : F.Hom G) (hg : G.VB)
    (hc : ∀ x, FibreCorankLEOne b x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto b x)
    (hs : ∀ x, lineSpan F x = ⊤) : ∃ L : HolLine Y.ratPt, (G.twist L).Generated := by
  apply generated_via_image hD b hg hc hn
  intro _
  exact lineSpan_quotient (b.codRestrict b.range fun _ v ↦ ⟨v,rfl⟩)
    (fun x ↦ (b x).surjective_rangeRestrict) hs

/-- In rank two both ends of the exact sequence are lines. This gives an
independent seed: the source of the contraction may itself be inside a failed
interval, and does not need a model, local freeness or any global sections. -/
theorem rank_two_span_of_corank (hD : SNC Y.π D) (b : F.Hom G)
    (hg : ∀ x, G.FreeAt x (Fin 2)) (hc : ∀ x, FibreCorankLEOne b x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto b x) :
    ∀ x, lineSpan G x = ⊤ := by
  have hv : G.VB := fun x ↦ (hg x).vbAt
  obtain ⟨L,⟨e⟩⟩ := quotient_line_of_corank hD b hv.ft hc hn
  let B := (holLine (Y := Y) L).transport e
  have hq : ∀ x, b.range.quotient.FreeAt x Unit := ModSh.exists_lineBundle_iff.mp ⟨L,⟨e⟩⟩
  have hl : ∀ x, b.range.mod.FreeAt x Unit := by
    intro x
    obtain ⟨r,d,hi,hj,he⟩ := subbundle_ranks b.range hv (B.bc.vb B.vb) x
    obtain ⟨u⟩ := (hg x).exists_basis
    obtain ⟨v⟩ := hj.exists_basis
    obtain ⟨w⟩ := (hq x).exists_basis
    have hd : d = 1 := by
      simpa using (finrank_eq_card_basis v).symm.trans (finrank_eq_card_basis w)
    rw [finrank_eq_card_basis u,Fintype.card_fin,hd] at he
    exact hi.reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_unit]; omega))
  obtain ⟨K,⟨f⟩⟩ := ModSh.exists_lineBundle_iff.mpr hl
  obtain ⟨_,ht⟩ := extension_generated ((holLine (Y := Y) K).transport f) B (sub_exact b.range)
  exact lineSpan_of_generated ht

/-- Descend from a generated upper grade even when the contracted Higgs map
fails the old surjectivity test at *every interior point*. -/
theorem down_corank_one {K : ModSh.{0,0,0} Y.X.𝒪} (hD : SNC Y.π D) (hK : K.VB)
    (a : F.Hom (G.tensor ((φ).pullMod K))) (hf : F.VB) (hg : G.VB)
    (hc : ∀ x, FibreCorankLEOne (contract hK a) x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto (contract hK a) x)
    (hs : ∀ x, lineSpan F x = ⊤) : ∀ x, lineSpan G x = ⊤ := by
  obtain ⟨_,h⟩ := generated_of_corank hD (contract hK a) hg hc hn
    (span_tensor hf hs (dual_vb hK))
  exact lineSpan_of_generated h

/-- A three-grade step in arbitrary rank. The outgoing arrow need only be
injective on the image of the incoming contraction, not on the whole grade.
No model or local freeness of the uppermost grade is needed. -/
theorem up_on_range {K : ModSh.{0,0,0} Y.X.𝒪} {E : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (hD : SNC Y.π D) (hK : K.VB) (b : E.Hom F) (a : F.Hom (G.tensor ((φ).pullMod K)))
    (hf : F.VB) (hg : G.VB) (hc : ∀ x, FibreCorankLEOne b x)
    (hn : ∀ x : Y.ratPt, x.val.support ∉ D → ¬ FibreOnto b x)
    (ha : ∀ x, FibreMinor (a.comp b.range.subtype) x)
    (hs : ∀ x, lineSpan G x = ⊤) : ∀ x, lineSpan F x = ⊤ := by
  obtain ⟨_,ht⟩ := generated_via_image hD b hf hc hn
    (fun hi ↦ up hK (a.comp b.range.subtype) hi hg ha hs)
  exact lineSpan_of_generated ht

end Comparison
end Positive.Active.SelectedFrame.SectionModel.VBHigher

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Adjacent
variable {r h W} {n l : ℕ} {D : W.T.X.Line}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
open Positive.Active.SelectedFrame.SectionModel.VBHigher
local notation "θ" i => degreeLogArrow (r := r) (h := h) (T := T) (n := n) i
local notation "κ₀" => logCotangent_vb T.B.active_snc

/-- Contraction of the glued analytic arrow, before any realization. -/
def degreeContraction (i : ℕ) :=
  contract (Y := T.B.Z) (K := logCotangent T.B.Z.π Δ)
    (F := (ℛ (i+1)).toMod) (G := (ℛ i).toMod) (κ₀) (θ i)

local notation "β₀" i => degreeContraction (r := r) (h := h) (T := T) (n := n) i

/-- A test on the given analytic logarithmic arrow, not an assumption about
algebraic models or about the existence of an auxiliary subbundle. -/
def ContractionCorankOne (i : ℕ) : Prop :=
  (∀ y, FibreCorankLEOne (β₀ i) y) ∧
  ∀ y : T.B.Z.ratPt, y.val.support ∉ Δ → ¬ FibreOnto (β₀ i) y

local notation "𝒞₁" i => ContractionCorankOne (r := r) (h := h) (T := T) (n := n) i

/-- A rank-two reading with a rank-one contraction cannot witness a failed
span, even if the next reading has *no* freeness or algebraicity input. -/
theorem degreeReadings_span_rank_two {i : ℕ} (x : 𝓟)
    (hr : finrank ℂ ((ℛ i).valueSpace x) = 2)
    (hb : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → (ℛ i).toMod.VBAt y)
    (hc : 𝒞₁ i) : ∀ y, lineSpan (ℛ i).toMod y = ⊤ := by
  have hf := r.degreeReadings_rank h W T.B n (i : ℤ) x hb
  rw [hr] at hf
  exact rank_two_span_of_corank (Y := T.B.Z) (G := (ℛ i).toMod)
    T.B.active_snc (β₀ i) hf hc.1 hc.2

/-- The two arrows really are consecutive: the contraction takes values in
`j+1` and the uncontracted arrow from `j+1` is tested only on that image. -/
def ContractionImageMinor (j : ℕ) : Prop :=
  (𝒞₁ (j+1)) ∧ ∀ y, FibreMinor ((θ j).comp (β₀ (j+1)).range.subtype) y

local notation "𝓜₁" j => ContractionImageMinor (r := r) (h := h) (T := T) (n := n) j

/-- Test only intervals blocked by the two original residue tests. The new
options are a restricted minor from the left, a corank-one contraction from
the right, or a rank-two grade with a corank-one contraction anywhere inside.
None of the three asks for sections or algebraic models. -/
def CorankCuts : Prop :=
  ∀ a c : ℕ, a ≤ c → c ≤ r.graphP₀ h n →
    (∀ i, a ≤ i → i ≤ c → ∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x)) →
    (∀ j, j+1 = a → ∃ y, ¬ FibreMinor (θ j) y) →
    (c < r.graphP₀ h n → ∃ y, ¬ FibreOnto (β₀ c) y) →
    (∃ j, j+1 = a ∧ 𝓜₁ j) ∨ (c < r.graphP₀ h n ∧ 𝒞₁ c) ∨
      ∃ i, a ≤ i ∧ i ≤ c ∧ (∃ x : 𝓟, finrank ℂ ((ℛ i).valueSpace x) = 2) ∧ 𝒞₁ i

open private spanByIntervals from GenusSpan40

/-- The first failing interval cannot have any of the three new entrances. -/
theorem degreeReadings_span_of_corank_cuts
    (hv : ∀ d ≤ r.graphP₀ h n, (ℛ d).toMod.VB)
    (cuts : CorankCuts (h := h) (T := T) (n := n)) :
    ∀ d ≤ r.graphP₀ h n, ∀ y, lineSpan (ℛ d).toMod y = ⊤ := by
  classical
  refine spanByIntervals (r.graphP₀ h n) (fun i ↦ ∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x))
    (fun i ↦ ∀ y, lineSpan (ℛ i).toMod y = ⊤) (fun j ↦ (∀ y, FibreMinor (θ j) y) ∨ 𝓜₁ j)
    (fun j ↦ (∀ y, FibreOnto (β₀ j) y) ∨ 𝒞₁ j) ?_ ?_ ?_ ?_
  · intro d hd hs
    obtain ⟨x,hx⟩ := not_forall.mp hs
    obtain ⟨A⟩ := (r.degreeReadings_model_iff h W T.B n (d : ℤ) x).mpr
      ⟨fun y _ ↦ hv d hd y, fun hbig ↦ (hx hbig).elim⟩
    exact analytic_span A.vb.fp A.bc
  · rintro d hd (hu | ⟨hc,hm⟩)
    · exact up (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) hu
    · exact up_on_range T.B.active_snc (κ₀) (β₀ (d+1)) (θ d) (hv (d+1) hd) (hv d hd.le)
        hc.1 hc.2 hm
  · rintro d hd (ho | hc)
    · exact down (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) ho
    · exact down_corank_one T.B.active_snc (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) hc.1 hc.2
  · intro a c hac hc hr hl hd
    rcases cuts a c hac hc hr (fun j hj ↦ not_forall.mp (fun hu ↦ hl j hj (.inl hu)))
        (fun ht ↦ not_forall.mp (fun ho ↦ hd ht (.inl ho))) with
      ⟨j,hj,hleft⟩ | ⟨ht,hright⟩ | ⟨i,hi,hi',⟨x,hx⟩,hrank⟩
    · exact (hl j hj (.inr hleft)).elim
    · exact (hd ht (.inr hright)).elim
    · exact ⟨i,hi,hi',degreeReadings_span_rank_two (r := r) (h := h) (T := T) (n := n)
        (i := i) x hx (fun y _ ↦ hv i (hi'.trans hc) y) hrank⟩

/-- Exclude the original `IntervalDefect`, not just a modified failure test. -/
theorem not_intervalDefect_of_corank_cuts
    (hv : ∀ d ≤ r.graphP₀ h n, (ℛ d).toMod.VB)
    (cuts : CorankCuts (h := h) (T := T) (n := n)) :
    ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  rintro ⟨a,c,ha,hc,hi,_⟩
  obtain ⟨y,hy⟩ := (hi a le_rfl ha).2
  exact hy (degreeReadings_span_of_corank_cuts (r := r) (h := h) (T := T) (n := n)
    hv cuts a (ha.trans hc) y)

/-- Local freeness is a separate issue. With that obstruction absent,
the residue tests alone now supply all simultaneous algebraic models. -/
theorem simultaneous_models_of_corank_cuts
    (h₀ : ¬ OccupiedDefect (h := h) (T := T) (n := n))
    (cuts : CorankCuts (h := h) (T := T) (n := n)) :
    ∀ d ≤ r.graphP₀ h n, Nonempty (Realization (ℛ d).toMod) := by
  exact (simultaneous_models_iff (r := r) (h := h) (T := T) (n := n)).mpr
    ⟨h₀, not_intervalDefect_of_corank_cuts (r := r) (h := h) (T := T) (n := n)
      (free_of_no_occupied_defect h₀) cuts⟩

end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
