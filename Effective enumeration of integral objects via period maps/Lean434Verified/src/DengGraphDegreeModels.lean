import DengGraphDeepEmbedded
import DengGraphDegreeFree
import DengVBWindow
import WholeArcWindow

/-! # Algebraization and descent on the actual tensor grades

Unlike a line-top presentation, this construction never asks that the
first *ambient* grade have rank one. The rank test is made in the concrete
value space on the open sheet. Descent below works for prescribed analytic
arrows; identifying those with the period differential is separate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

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
section AtDegree
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m) (n : ℕ) (k : ℤ)
local notation "Δ" => B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" => r.degreeReadings h B n k Set.univ

/-- Local freeness outside the divisor has already been proved for every degree. -/
theorem degreeReadings_vb_iff : (ℛ).toMod.VB ↔
    ∀ y : B.Z.ratPt, y.val.support ∈ Δ → (ℛ).toMod.VBAt y := by
  refine ⟨fun hv y _ ↦ hv y, fun hb y ↦ ?_⟩
  by_cases hy : y.val.support ∈ Δ
  · exact hb y hy
  obtain ⟨d,hd⟩ := r.degreeReadings_freeAt_off h B n k y hy
  exact hd.vbAt

/-- Compute the rank on the entire compactification from one punctured value
space. In particular, a vanishing grade stays zero on the divisor. -/
theorem degreeReadings_rank (x : 𝓟) (hb : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → (ℛ).toMod.VBAt y) :
    ∀ y : B.Z.ratPt, (ℛ).toMod.FreeAt y (Fin (finrank ℂ ((ℛ).valueSpace x))) := by
  classical
  have := ret_ratPt_connected B.Z
  have hv := (r.degreeReadings_vb_iff h W B n k).mpr hb
  have hf (y : B.Z.ratPt) : ∃ d : ℕ, (ℛ).toMod.FreeAt y (Fin d) := by
    obtain ⟨ι,hi,q⟩ := hv y
    let _ := Fintype.ofFinite ι
    exact ⟨_,q.reindex (Fintype.equivFin ι)⟩
  choose d hd using hf
  have hc := rank_locally_constant hd
  have h₀ := r.degreeReadings_freeAt_finrank h B n k x Filter.univ_mem
  obtain ⟨a⟩ := (hd x.val.val).exists_basis
  obtain ⟨c⟩ := h₀.exists_basis
  have he : d x.val.val = finrank ℂ ((ℛ).valueSpace x) := by
    simpa using (Module.finrank_eq_card_basis a).symm.trans (Module.finrank_eq_card_basis c)
  exact fun y ↦ (hd y).reindex (finCongr ((hc.apply_eq_of_preconnectedSpace y x.val.val).trans he))

/-- Only large grades need generation, and even for them no algebraic
presentation or choice of equations is required on the right. -/
theorem degreeReadings_model_iff (x : 𝓟) : Nonempty (Realization (ℛ).toMod) ↔
    (∀ y : B.Z.ratPt, y.val.support ∈ Δ → (ℛ).toMod.VBAt y) ∧
    (1 < finrank ℂ ((ℛ).valueSpace x) → ∀ y : B.Z.ratPt, lineSpan (ℛ).toMod y = ⊤) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨fun y _ ↦ A.bc.vb A.vb y,fun _ ↦ analytic_span A.vb.fp A.bc⟩
  rintro ⟨hb,hs⟩
  by_cases hbig : 1 < finrank ℂ ((ℛ).valueSpace x)
  · have hv := (r.degreeReadings_vb_iff h W B n k).mpr hb
    obtain ⟨Q⟩ := (presentation_iff_lineSpan hv).mpr (hs hbig)
    exact ⟨Q.realize hv⟩
  have := ret_ratPt_connected B.Z
  exact (Built.of_small (r.degreeReadings_rank h W B n k x hb) ⟨x.val.val,not_lt.mp hbig⟩).model

end AtDegree

section Adjacent
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D

/-- The end summand here is allowed to have arbitrary rank. -/
theorem GraphDeepChoice.initialAt (Q : r.GraphDeepChoice h W n start T)
    (hm : r.graphP₀ h n = m) (A : Realization (ℛ m).toMod) :
    ∃ i : (Λ).toMod.Hom A.alg, i ≠ 0 ∧ (∀ x, Function.Injective (i x)) ∧
      i.range = saturation i ∧ ∀ x, Module.IsTorsionFree (T.B.Z.X.𝒪 x) (i.range.quotient x) := by
  subst m
  obtain ⟨_,_,_,i,⟨hi,_,_,hrest⟩,-⟩ := Q.embedded.saturated r h W T.B A.vb A.bc
  exact ⟨i,hi,hrest⟩

/-- Build all models at once, including the initial block. The rank test for
all blocks can be made at a *single* point of the open sheet. -/
theorem degreeReadings_models_iff (x : 𝓟) :
    Nonempty (∀ i : Fin (r.graphP₀ h n + 1), Realization (ℛ i.val).toMod) ↔
    ∀ i : Fin (r.graphP₀ h n + 1),
      (∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → (ℛ i.val).toMod.VBAt y) ∧
      (1 < finrank ℂ ((ℛ i.val).valueSpace x) → ∀ y, lineSpan (ℛ i.val).toMod y = ⊤) := by
  constructor
  · rintro ⟨A⟩ i
    exact (r.degreeReadings_model_iff h W T.B n i.val x).mp ⟨A i⟩
  intro H
  exact ⟨fun i ↦ Classical.choice ((r.degreeReadings_model_iff h W T.B n i.val x).mpr (H i))⟩

/-- A simultaneous choice satisfying all the exact comparison identities.
The algebraic arrows are unique after fixing the comparisons. -/
theorem GraphDeepChoice.descend (Q : r.GraphDeepChoice h W n start T)
    (hm : r.graphP₀ h n = m+1) (x : 𝓟)
    (hb : ∀ (i : Fin (m+2)) (y : T.B.Z.ratPt), y.val.support ∈ Δ → (ℛ i.val).toMod.VBAt y)
    (hs : ∀ i : Fin (m+2), 1 < finrank ℂ ((ℛ i.val).valueSpace x) →
      ∀ y, lineSpan (ℛ i.val).toMod y = ⊤)
    (θ : ∀ j : Fin (m+1), LocalArrow (ℛ j.succ.val).toMod
      ((ℛ j.castSucc.val).toMod.tensor ((φ).pullMod (𝒦)))) :
    ∃ (A : ∀ i : Fin (m+2), Realization (ℛ i.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (i : (Λ).toMod.Hom (A (Fin.last (m+1))).alg),
      (∀ j : Fin (m+1), ∀ a, (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) a =
        (θ j).glue ↔ a = f j) ∧ i ≠ 0 ∧ (∀ y, Function.Injective (i y)) ∧
      i.range = saturation i ∧ (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (i.range.quotient y)) ∧
      let C := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      (Chain.ofGrading C).p₀ = r.graphP₀ h n ∧ (Chain.ofGrading C).p₀ ≤ l ∧
      ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB := by
  let A := fun j : Fin (m+2) ↦ Classical.choice
    ((r.degreeReadings_model_iff h W T.B n j.val x).mpr ⟨hb j,hs j⟩)
  have hd := fun j : Fin (m+1) ↦ LocalArrow.descend (A j.succ) (A j.castSucc)
    (logCotangent_vb T.B.active_snc) (θ j)
  let f := fun j ↦ (hd j).exists.choose
  obtain ⟨i,hi,hin,hsa,ht⟩ := Q.initialAt hm (A (Fin.last (m+1)))
  have he := (gradingOfBlocks_spec (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f).1.trans hm.symm
  refine ⟨A,f,i,?_,hi,hin,hsa,ht,he,he.le.trans Q.length,
    gradingOfBlocks_last_vb (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f⟩
  intro j a
  exact ⟨fun ha ↦ (hd j).unique ha (hd j).exists.choose_spec,fun ha ↦ by rw [ha]; exact (hd j).exists.choose_spec⟩
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
