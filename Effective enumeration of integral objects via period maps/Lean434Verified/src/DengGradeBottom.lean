import DengGradePeriod
import DengFibreTransport

/-! # The genuine bottom of the zero-weight filtration

The convention `outgoing ... 0 = 0` on a finite window has no bearing on the
VHS outside the window. We test the two actual filtration steps at the ordinary
centre before using that convention. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit false

namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open AlgebraicBlocks HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n : ℕ} {F : Cn n → Flag M} {z : Cn n} {p : ℤ}
    {Y : SchFT ℂ} {x : Y.ratPt} {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {K : ModSh.{0,0,0} Y.X.𝒪}

/-- The predecessor grade vanishes on a plateau of the actual filtration. -/
theorem grade_pred_eq_bot (A : Flag M) (he : A.fil (p-1) = A.fil p) :
    A.grade (p-1) = ⊥ := by
  refine bot_unique fun w hw ↦ ?_
  have hx : w ∈ A.fil (p-1+1) := by rw [sub_add_cancel, ← he]; exact hw.1
  have hq := Q_on_grade A (p-1) hw
  rw [ite_eq_left rfl, Flag.Q, sub_apply, A.P_eq hw.1, A.P_eq hx, sub_self] at hq
  exact hq.symm

theorem lowering_eq_zero_of_plateau (he : (F z).fil (p-1) = (F z).fil p)
    (v : Cn n) {w : V} (hw : w ∈ (F z).grade p) : lowering F z v w = 0 := by
  have hm : lowering F z v w ∈ (F z).grade (p-1) := lowering_degree _ _ _ p _ hw
  rw [grade_pred_eq_bot _ he] at hm
  exact hm

theorem lowering_eq_zero_of_full (hf : (F z).fil p = ⊤)
    (v : Cn n) {w : V} (hw : w ∈ (F z).grade p) : lowering F z v w = 0 := by
  apply lowering_eq_zero_of_plateau _ v hw
  exact le_antisymm (by rw [hf]; exact le_top) ((F z).pos.anti (by omega))

/-- Zero contraction is valid here because the differential lands in a zero grade. -/
theorem ContractAt.of_plateau {a : P x →ₛₗ[fibreEval x] V}
    (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hs : Submodule.span ℂ (Set.range a) = (F z).grade p)
    (he : (F z).fil (p-1) = (F z).fil p) :
    ContractAt (Y := Y) (x := x) (P := P) (B := B) (K := K) F z p a 0 := by
  refine ⟨hh, hs, fun v ↦ ⟨0, fun u ↦ ?_⟩⟩
  have hu : a u ∈ (F z).grade p := hs ▸ Submodule.subset_span ⟨u, rfl⟩
  exact (lowering_eq_zero_of_plateau he v hu).symm

theorem ContractAt.outgoing_bottom {l : ℕ}
    {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} (d : AnalyticMaps A K)
    (e : A 0 = P) {a : P x →ₛₗ[fibreEval x] V}
    (hc : ContractAt (Y := Y) (x := x) (P := P) (B := P) (K := K) F z p a 0) :
    ∃ b : A 0 x →ₛₗ[fibreEval x] V, ContractAt F z p b (outgoing A d 0) := by
  subst P
  exact ⟨a, hc⟩

#print axioms grade_pred_eq_bot
#print axioms lowering_eq_zero_of_plateau
#print axioms lowering_eq_zero_of_full
#print axioms ContractAt.of_plateau
#print axioms ContractAt.outgoing_bottom
end Positive.Active.Deng.BlockRead

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

open Deng.BlockRead Deng.AlgebraicBlocks Q478.Twelve.PolarizedDifferential

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
/-- The full chart is a local coordinate system, with its given crossing inverse. -/
theorem holIsoAt_t : HolIsoAt I.t x := by
  have hc := crossing_coord D I.ι I.C
  have ht : I.t x ∈ interiorBox (I.n + I.C.dim) I.C.radius := hc.2.2.2.1.mapsTo I.C.mem_patch
  refine ⟨hc.2.1 I.C.mem_patch, I.point, hc.2.2.1 ht, ?_, ?_⟩
  · filter_upwards [I.C.open_patch.mem_nhds I.C.mem_patch] with y hy using I.point_coord hy
  · filter_upwards [open_interiorBox.mem_nhds ht] with t ht using (crossing_right D I.ι I.C ht).2

omit [IsOpenImmersion j.hom] in
/-- Reference ranks are ranks of the ordinary period germ, not of a truncation. -/
theorem periodAt_rank (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ) (p : ℤ) :
    stepRank (I.m.periodAt (I.t x) (I.t x)) p = I.m.rankAtCenter p := by
  have ht := (I.at_off I.C.mem_patch hx).1
  rw [I.m.periodAt_center ht]
  exact I.m.rank_eq ht p

omit [IsOpenImmersion j.hom] in
theorem periodAt_full (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ) {p : ℤ}
    (hf : I.m.rankAtCenter p = k) : (I.m.periodAt (I.t x) (I.t x)).fil p = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact (I.periodAt_rank hx p).trans (hf.trans (by simp [Cn]))

omit [IsOpenImmersion j.hom] in
theorem periodAt_plateau (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ) {p : ℤ}
    (he : I.m.rankAtCenter (p-1) = I.m.rankAtCenter p) :
    (I.m.periodAt (I.t x) (I.t x)).fil (p-1) = (I.m.periodAt (I.t x) (I.t x)).fil p := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq ((I.m.periodAt _ _).pos.anti (by omega))
  exact (I.periodAt_rank hx p).trans (he.symm.trans (I.periodAt_rank hx (p-1)).symm)

omit [IsOpenImmersion j.hom] in
theorem rankAtCenter_pred_of_full {p : ℤ} (hf : I.m.rankAtCenter p = k) :
    I.m.rankAtCenter (p-1) = I.m.rankAtCenter p := by
  refine le_antisymm ?_ (I.rankAtCenter_anti (by omega))
  rw [hf]
  unfold BoxMarking.rankAtCenter stepRank
  exact (Submodule.finrank_le _).trans (by simp [Cn])

omit [IsOpenImmersion j.hom] in
/-- In the effective marked model the lower bound is zero. -/
theorem rankAtCenter_of_nonpos {p : ℤ} (hp : p ≤ 0) : I.m.rankAtCenter p = k := by
  let A := I.m.q (logCenter (normalAxes I.n I.C.dim) I.s)
  have ha : A.fil p = ⊤ := top_unique (A.pos.top.symm.le.trans (A.pos.anti hp))
  change finrank ℂ (A.fil p) = k
  rw [ha, finrank_top]
  simp [Cn]

omit [IsOpenImmersion j.hom] in
/-- A lower bound for the support of the actual rank jumps suffices. No claim is
made that the window itself detects all the jumps below its first position. -/
theorem rankAtCenter_of_support {p : ℤ}
    (hmin : ∀ i : ℤ, I.m.rankAtCenter (i+1) < I.m.rankAtCenter i → p ≤ i) :
    I.m.rankAtCenter p = k := by
  by_cases hp : p ≤ 0
  · exact I.rankAtCenter_of_nonpos hp
  suffices ∀ i : ℤ, 0 ≤ i → i ≤ p → I.m.rankAtCenter i = k from
    this p (by omega) le_rfl
  intro i hi
  induction i, hi using Int.leInduction with
  | base => exact fun _ ↦ I.rankAtCenter_of_nonpos le_rfl
  | succ i hi ih =>
    intro hle
    have hge : I.m.rankAtCenter i ≤ I.m.rankAtCenter (i+1) :=
      le_of_not_gt fun hlt ↦ (show ¬p ≤ i by omega) (hmin i hlt)
    exact (le_antisymm (I.rankAtCenter_anti (by omega)) hge).trans (ih (by omega))

#print axioms rankAtCenter_of_support
#print axioms holIsoAt_t
#print axioms periodAt_rank
#print axioms periodAt_full
#print axioms periodAt_plateau
#print axioms rankAtCenter_pred_of_full
#print axioms rankAtCenter_of_nonpos
end GeneralChart

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
variable (p : ℤ) {x : D.Z.ratPt} (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ)
local notation "Iₓ" => r.generalChart h D x
local notation "zₓ" => GeneralChart.t (Iₓ) x
local notation "Φₓ" => BoxMarking.periodAt (GeneralChart.m (Iₓ)) (zₓ)
local notation "Pₓ" => r.generalGrade h D p
local notation "Kₓ" => logCotangent D.Z.π D.boundary.divisor

namespace ChartLift.Logged
variable {r h D p} {b₁ l b₂ l₂ : ℕ}
    {C : r.ChartLift h D x p b₁ l} {C' : r.ChartLift h D x (p-1) b₂ l₂}
    (N : C.Logged C')

/-- Equality for the specific chart readout, before forgetting the local frame. -/
theorem marked_span_at (hy : x.val.support ∉ Δ) :
    Submodule.span ℂ (Set.range (N.marked hy N.chart_mem).sourceEval) =
      ((Φₓ) (zₓ)).grade p := by
  have hs := BoxMarking.MatrixAt.sourceEval_span (Z := D.Z) (E := Δ) (x := x)
    (P₁ := Pₓ) (B₁ := r.generalGrade h D (p-1)) (i := ()) (hi := N.chart_mem)
    (fun _ : Unit ↦ N.chart) (N.marked hy N.chart_mem)
  refine hs.trans ?_
  rw [(Iₓ).m.periodAt_center ((Iₓ).at_off (Iₓ).C.mem_patch hy).1]
  exact congrArg (fun t ↦ ((Iₓ).m.q (logBranch (normalAxes (Iₓ).n (Iₓ).C.dim) t)).grade p)
    (N.coord x N.chart_mem)

#print axioms marked_span_at
end ChartLift.Logged

include hx in
/-- Read the genuine quotient at an ordinary centre in the given marking. Only the
three automatic ordinary rank bounds at this very point are used. -/
theorem gradeBottom_span :
    ∃ a : (Pₓ) x →ₛₗ[fibreEval x] Cn k₀,
      Submodule.span ℂ (Set.range a) = ((Φₓ) (zₓ)).grade p := by
  refine (r.exists_generalLogged h D x p ((Iₓ).rankBound_off _ hx)
    ((Iₓ).rankBound_off _ hx) ((Iₓ).rankBound_off _ hx) (W := Set.univ) univ_mem).elim ?_
  exact fun N _ ↦ ⟨(N.marked hx N.chart_mem).sourceEval, N.marked_span_at hx⟩

#print axioms gradeBottom_span

include hx in
/-- The numerical test can be taken on the actual zero-weight subsheaf. -/
theorem generalFlag_stalk_rank_off :
    finrank ((HolSheaf D.Z.ratPt) x) ((r.generalFlag h D p).mod x) = (Iₓ).m.rankAtCenter p := by
  obtain ⟨B⟩ := (r.generalFlag_freeAt_off h D p x hx).exists_basis
  exact (finrank_eq_card_basis B).trans (Fintype.card_fin _)

include hx in
theorem gradeBottom_rank_of_top (ht : r.generalFlag h D p = ⊤) : (Iₓ).m.rankAtCenter p = k₀ := by
  rw [← r.generalFlag_stalk_rank_off h D p hx, ht, ← r.generalFlag_top h D (le_refl 0),
    r.generalFlag_stalk_rank_off h D 0 hx]
  exact (Iₓ).rankAtCenter_of_nonpos (le_refl 0)

include hx in
/-- Vanishing on the *whole* homogeneous piece of the actual period germ. -/
theorem gradeBottom_lowering (hf : (Iₓ).m.rankAtCenter p = k₀)
    (v : Cn ((Iₓ).n + (Iₓ).C.dim)) {w : Cn k₀} (hw : w ∈ ((Φₓ) (zₓ)).grade p) :
    lowering (Φₓ) (zₓ) v w = 0 :=
  lowering_eq_zero_of_full ((Iₓ).periodAt_full hx hf) v hw

include hx in
/-- Already enough: the actual predecessor has no jump. This also handles gaps in
support, without a bound at any crossing or a choice of global graded maps. -/
theorem gradeContract_of_plateau (he : (Iₓ).m.rankAtCenter (p-1) = (Iₓ).m.rankAtCenter p) :
    ∃ a : (Pₓ) x →ₛₗ[fibreEval x] Cn k₀,
      ContractAt (Y := D.Z) (x := x) (K := Kₓ) (P := Pₓ) (B := Pₓ) (Φₓ) (zₓ) p a 0 := by
  obtain ⟨a, hs⟩ := r.gradeBottom_span h D p hx
  have hh := (Iₓ).m.periodAt_horizontal ((Iₓ).at_off (Iₓ).C.mem_patch hx).1
  exact ⟨a, ContractAt.of_plateau hh hs ((Iₓ).periodAt_plateau hx he)⟩

include hx in
/-- A full step on the actual prolonged flag, tested on just this stalk. -/
theorem gradeBottomContract_at
    (hr : finrank ((HolSheaf D.Z.ratPt) x) ((r.generalFlag h D p).mod x) = k₀) :
    HolIsoAt (Iₓ).t x ∧ ((Φₓ) (zₓ)).fil p = ⊤ ∧
    (∀ v w, w ∈ ((Φₓ) (zₓ)).grade p → lowering (Φₓ) (zₓ) v w = 0) ∧
    ∃ a : (Pₓ) x →ₛₗ[fibreEval x] Cn k₀,
      ContractAt (Y := D.Z) (x := x) (K := Kₓ) (P := Pₓ) (B := Pₓ) (Φₓ) (zₓ) p a 0 := by
  rw [r.generalFlag_stalk_rank_off h D p hx] at hr
  exact ⟨(Iₓ).holIsoAt_t, (Iₓ).periodAt_full hx hr, fun v _ ↦ r.gradeBottom_lowering h D p hx hr v,
    r.gradeContract_of_plateau h D p hx ((Iₓ).rankAtCenter_pred_of_full hr)⟩

#print axioms generalFlag_stalk_rank_off
#print axioms gradeBottom_rank_of_top
#print axioms gradeBottom_lowering
#print axioms gradeContract_of_plateau
#print axioms gradeBottomContract_at
end SelectedFrame.Restriction
end Positive.Active

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "K₁" => logCotangent X.T.B.Z.π D₁
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "𝒢" => X.r.generalGrade h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht
open Deng.BlockRead Q478.Twelve.PolarizedDifferential
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)

include hb in
/-- Only one full-rank witness is necessary, even if that centre is not ordinary. -/
theorem weight_bottom_rank (hf : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (x : (Z₁).ratPt) : (𝒞 x).m.rankAtCenter j = k₀ := by
  have := ret_ratPt_connected (Z₁)
  obtain ⟨y, hy⟩ := hf
  have hc := rank_locally_constant (X.weight_free h j hb 0)
  have he : (𝒞 x).m.rankAtCenter j = (𝒞 y).m.rankAtCenter j := by
    simpa only [Fin.val_zero, Nat.cast_zero, add_zero] using hc.apply_eq_of_preconnectedSpace x y
  exact he.trans hy

theorem weight_block_zero : (T₀).block 0 = (𝒢) j := by
  simpa only [Fin.castSucc_zero, Fin.val_zero, Nat.cast_zero, add_zero] using
    X.weight_block h j hb ht 0

variable {y₀ : X.T.B.Z.ratPt} (hx : y₀.val.support ∉ (Set.range X.T.B.w.hom)ᶜ)
local notation "zₓ" => GeneralChart.t (𝒞 y₀) y₀
local notation "Φₓ" => BoxMarking.periodAt (GeneralChart.m (𝒞 y₀)) (zₓ)

include hx in
/-- At index zero the maps between higher blocks are immaterial. The predecessor
rank equality, on the other hand, is in the untruncated marking. -/
theorem windowContract_of_plateau (d : AnalyticMaps (T₀).block K₁)
    (he : (𝒞 y₀).m.rankAtCenter (j-1) = (𝒞 y₀).m.rankAtCenter j) :
    ∃ a : (T₀).block 0 y₀ →ₛₗ[fibreEval y₀] Cn k₀,
      ContractAt (Y := Z₁) (K := K₁) (P := (T₀).block 0) (B := (T₀).block (prev 0))
        (x := y₀) (Φₓ) (zₓ) j a (outgoing (Y := Z₁) (M := K₁) (T₀).block d 0) := by
  obtain ⟨a, ha⟩ := X.r.gradeContract_of_plateau h X.T.B j (x := y₀) hx he
  exact ContractAt.outgoing_bottom (Y := Z₁) (x := y₀) (K := K₁) (l := l) (A := (T₀).block)
    (P := (𝒢) j) (V := Cn k₀) (F := Φₓ) (z := zₓ) (p := j) (a := a)
    d (X.weight_block_zero h j hb ht) ha

include hx in
/-- The period germ is fixed by the general chart at `y₀`. One actual bottom
witness propagates to every ordinary centre of the given weight window. -/
theorem windowBottomContract_at (d : AnalyticMaps (T₀).block K₁)
    (hf : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) :
    HolIsoAt (𝒞 y₀).t y₀ ∧ ((Φₓ) (zₓ)).fil j = ⊤ ∧
    (∀ v w, w ∈ ((Φₓ) (zₓ)).grade j → lowering (Φₓ) (zₓ) v w = 0) ∧
    ∃ a : (T₀).block 0 y₀ →ₛₗ[fibreEval y₀] Cn k₀,
      ContractAt (Y := Z₁) (K := K₁) (P := (T₀).block 0) (B := (T₀).block (prev 0))
        (x := y₀) (Φₓ) (zₓ) j a (outgoing (Y := Z₁) (M := K₁) (T₀).block d 0) := by
  have hr := X.weight_bottom_rank h j hb hf y₀
  exact ⟨(𝒞 y₀).holIsoAt_t, (𝒞 y₀).periodAt_full hx hr,
    fun v _ ↦ X.r.gradeBottom_lowering h X.T.B j (x := y₀) hx hr v,
    X.windowContract_of_plateau h j hb ht (y₀ := y₀) hx d ((𝒞 y₀).rankAtCenter_pred_of_full hr)⟩

#print axioms weight_bottom_rank
#print axioms weight_block_zero
#print axioms windowContract_of_plateau
#print axioms windowBottomContract_at
end Positive.Active.SelectedFrame.SectionModel
end
