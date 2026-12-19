import DengFibreTransport
import DengActiveIterate
import DengWindowSquare

/-! # Transport of a period chart to an assembled active arrow

The sheaf on the source may change by a quotient projection (only stalk
surjectivity at the point is used).  The target change is the actual
identification of the preceding block with the preceding quotient.
The marking, germ, chart and source readout are preserved. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks SelectedFrame.SectionModel.Consecutive
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Y : SchFT ℂ} {x : Y.ratPt} {l : ℕ} {D E : Set Y.X} (s : D ⊆ E)
  {R S : Fin (l+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {T : AnalyticFlag Y l}
  (src : ∀ i : Fin (l+1), (T.block i.succ).Hom (R i))
  (dst : ∀ i : Fin (l+1), T.block i.castSucc = S i) (t : Maps R S E)
  (u : ∀ i, ActiveLift (Y := Y) (P := R i) (B := S i) s (t i))
  {U : Type} (M : U → Model V) (p : ℤ)
local notation "θ₀" => ActiveLift.smallArrows (T := T) (θ := assemble R S E T src dst t) s
    (assemble_lift s R S T src dst t u)
local notation "K₀" => logCotangent Y.π D

theorem ContractAt.active_assembled (i : Fin (l+1)) (hs : Surjective (src i x))
    {w : U} {n : ℕ} {F : Cn n → Flag (M w)} {z : Cn n}
    {b : R i x →ₛₗ[fibreEval x] V}
    (hu : ContractAt (Y := Y) (K := K₀) (P := R i) (B := S i) (x := x) F z p b (u i).small.glue) :
    ContractAt (Y := Y) (K := K₀) (P := T.block i.succ) (B := T.block (prev i.succ)) (x := x)
      F z p (b.comp (src i x)) (outgoing T.block (fun j ↦ (θ₀ j).glue) i.succ) :=
  ContractAt.assembled (Y := Y) (x := x) (D := D) (R := R) (S := S) (T := T)
    src dst (fun j ↦ (u j).small) i hs hu

/-- The chart is obtained from the given period germ; no fresh metric or
linearity test on the assembled sheaves is imposed. -/
theorem ContractAt.chart_assembled (i : Fin (l+1)) (hs : Surjective (src i x))
    (hc : ∃ (n : ℕ) (q : Y.ratPt → Cn n) (w : U) (F : Cn n → Flag (M w))
        (b : R i x →ₛₗ[fibreEval x] V), HolIsoAt q x ∧
      ContractAt (Y := Y) (K := K₀) (P := R i) (B := S i) (x := x) F (q x) p b (u i).small.glue) :
    ∃ (n : ℕ) (q : Y.ratPt → Cn n) (w : U) (F : Cn n → Flag (M w))
        (a : T.block i.succ x →ₛₗ[fibreEval x] V), HolIsoAt q x ∧
      ContractAt (Y := Y) (K := K₀) (P := T.block i.succ) (B := T.block (prev i.succ)) (x := x)
        F (q x) p a (outgoing T.block (fun j ↦ (θ₀ j).glue) i.succ) := by
  obtain ⟨n,q,w,F,b,hq,hb⟩ := hc
  exact ⟨n,q,w,F,b.comp (src i x),hq,
    ContractAt.active_assembled (Y := Y) (x := x) (R := R) (S := S) (T := T)
      s src dst t u M p i hs hb⟩

#print axioms ContractAt.active_assembled
#print axioms ContractAt.chart_assembled
end Positive.Active.Deng.BlockRead
end
