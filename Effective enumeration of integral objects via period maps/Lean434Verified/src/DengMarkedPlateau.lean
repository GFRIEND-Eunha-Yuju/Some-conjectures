import DengMarkedBottom

/-! # Vanishing of actual lowering at a filtration plateau

A zero rank difference at a single centre suffices for the bottom chart.
This works inside the nominal Hodge range, not just at nonpositive weights. -/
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

/-- A zero predecessor stalk in the *original* grading makes the true
lowering vanish. This does not require the index to be the lower endpoint
of the nominal Hodge model. -/
theorem bottom_of_zero_grade (d : T.Arrows D) (s : (T.block 0).Hom P)
    (hs : Surjective (s x.val)) (hz : B.FreeAt x.val (Fin 0))
    (h : MarkedAt (Y := Y) (P := P) (B := B) (K := K) m x p t b) :
    WindowMarked m T x p d 0 (fun z v w ↦ b z (s z.val v) (s z.val w)) := by
  obtain ⟨n,q,w,F,a,hq,hg⟩ := h
  obtain ⟨c⟩ := hz.exists_basis
  have hzero (v : B x.val) : v = 0 := c.repr.injective (Finsupp.ext fun i ↦ Fin.elim0 i)
  have ht (v : (B.tensor ((Y.π.anHolMap cxPt).pullMod K)) x.val) : v = 0 := by
    induction v using TensorProduct.induction_on with
    | zero => rfl
    | tmul u f => rw [hzero u, TensorProduct.zero_tmul]
    | add u v hu hv => rw [hu, hv, add_zero]
  refine ⟨n,q,w,F,fun z ↦ (a z).comp (s z),hq,hg.chart,?_,?_,?_⟩
  · refine ⟨hg.centre.horizontal, ?_, fun v ↦ ?_⟩
    · have hr : Set.range ((a x.val).comp (s x.val)) = Set.range (a x.val) :=
        hs.range_comp (a x.val)
      rw [hr,hg.centre.span]
    · obtain ⟨e,he⟩ := hg.centre.direction v
      refine ⟨0,fun u ↦ ?_⟩
      have H := he (s x.val u)
      rw [ht (t x.val (s x.val u)), map_zero] at H
      exact H
  · intro v hv
    exact hg.lift (s.rawMap v) (s.regAt hv)
  · filter_upwards [hg.metric] with y hy hy' v u
    exact hy hy' (s y v) (s y u)

#print axioms bottom_of_zero_grade
end WindowMarked
end Positive.Active.Deng.BlockRead
end
