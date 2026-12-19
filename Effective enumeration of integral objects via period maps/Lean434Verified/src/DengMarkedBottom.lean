import DengGradeBottom
import DengWindowMarkedGerm

/-! # The metric and differential at a genuine bottom step

The filtration on the effective marked VHS is full at every nonpositive
index. This is used before passing to the finite window: the formal zero
arrow of the window alone would say nothing about the actual lowering. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks SelectedFrame.SectionModel.Consecutive
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular SatSingular.GramImage SatSingular.GramTransition
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n : ℕ} {Y : SchFT ℂ} {D E : Set Y.X}
    {K : ModSh.{0,0,0} Y.X.𝒪} {P B Q : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

variable {U : Type} (m : U → Model V)

variable {l : ℕ} (T : AnalyticFlag Y l) (x : Off E) (p : ℤ)

namespace WindowMarked
variable {t : P.Hom (B.tensor ((Y.π.anHolMap cxPt).pullMod K))}
    (b : ∀ z : Off E, P z.val → P z.val → ℂ)

theorem bottom (d : T.Arrows D) (s : (T.block 0).Hom P) (hs : Surjective (s x.val))
    (hp : ∀ w, p ≤ (m w).lo) (h : MarkedAt (Y := Y) (P := P) (B := B) (K := K) m x p t b) :
    WindowMarked m T x p d 0 (fun z v w ↦ b z (s z.val v) (s z.val w)) := by
  obtain ⟨n,q,w,F,a,hq,hg⟩ := h
  have hf : (F (q x.val)).fil p = ⊤ :=
    top_unique ((F (q x.val)).pos.top.symm.le.trans ((F (q x.val)).pos.anti (hp w)))
  have he : (F (q x.val)).fil (p-1) = (F (q x.val)).fil p :=
    le_antisymm (by rw [hf]; exact le_top) ((F (q x.val)).pos.anti (by omega))
  have hspan : Submodule.span ℂ (Set.range ((a x.val).comp (s x.val))) =
      (F (q x.val)).grade p := by
    have hr : Set.range ((a x.val).comp (s x.val)) = Set.range (a x.val) :=
      hs.range_comp (a x.val)
    rw [hr,hg.centre.span]
  refine ⟨n,q,w,F,fun z ↦ (a z).comp (s z),hq,hg.chart,?_,?_,?_⟩
  · exact ContractAt.of_plateau (Y := Y) (x := x.val) (P := T.block 0) (B := T.block 0)
      (K := logCotangent Y.π D) (a := (a x.val).comp (s x.val)) hg.centre.horizontal hspan he
  · intro v hv
    exact hg.lift (s.rawMap v) (s.regAt hv)
  · filter_upwards [hg.metric] with y hy hy' v u
    exact hy hy' (s y v) (s y u)

#print axioms bottom
end WindowMarked
end Positive.Active.Deng.BlockRead
end
