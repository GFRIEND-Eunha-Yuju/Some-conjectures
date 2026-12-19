import DengWindowGerm

/-! # A common marked chart for the active differential and the Gram matrix

The chart, marking and all the representatives vary together. The metric is
fixed in advance on the complement of the full boundary, even when the
outgoing map has poles only on the smaller boundary. -/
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

def MarkedAt (x : Off E) (p : ℤ) (t : P.Hom (B.tensor ((Y.π.anHolMap cxPt).pullMod K)))
    (g : ∀ z : Off E, P z.val → P z.val → ℂ) : Prop :=
  ∃ (n : ℕ) (q : Y.ratPt → Cn n) (w : U) (F : Cn n → Flag (m w))
    (a : ∀ z : Y.ratPt, P z →ₛₗ[fibreEval z] V),
    HolIsoAt q x.val ∧ PeriodGerm (Y := Y) (P := P) (B := B) (K := K) x q F p a t g

namespace MarkedAt
variable {x : Off E} {p : ℤ} {l : ℕ} (s : D ⊆ E)
  {R S : Fin (l+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {T : AnalyticFlag Y l}
  (src : ∀ i : Fin (l+1), (T.block i.succ).Hom (R i))
  (dst : ∀ i : Fin (l+1), T.block i.castSucc = S i) (t : Maps R S E)
  (u : ∀ i, ActiveLift (Y := Y) (P := R i) (B := S i) s (t i))
local notation "θ₀" => ActiveLift.smallArrows (T := T) (θ := assemble R S E T src dst t) s
    (assemble_lift s R S T src dst t u)
local notation "K₀" => logCotangent Y.π D

theorem active_assembled (i : Fin (l+1)) (hs : Surjective (src i x.val))
    {b : ∀ z : Off E, R i z.val → R i z.val → ℂ}
    (h : MarkedAt (Y := Y) (P := R i) (B := S i) (K := K₀) m x p (u i).small.glue b) :
    MarkedAt (Y := Y) (P := T.block i.succ) (B := T.block (prev i.succ)) (K := K₀)
      m x p (outgoing T.block (fun j ↦ (θ₀ j).glue) i.succ)
      (fun z v w ↦ b z (src i z.val v) (src i z.val w)) := by
  obtain ⟨d,q,w,F,a,hq,ha⟩ := h
  exact ⟨d,q,w,F,fun z ↦ (a z).comp (src i z),hq,
    PeriodGerm.assembled (Y := Y) (x := x) (D := D) (R := R) (S := S) (T := T)
      src dst (fun j ↦ (u j).small) i hs ha⟩

variable {k : ℕ} {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps A K}
    {N L : ModSh.{0,0,0} Y.X.𝒪} {θ : N.Hom (L.tensor K)} (W : Matched A d k θ)
    {H : Off E → Type} [∀ z, NormedAddCommGroup (H z)] [∀ z, InnerProductSpace ℂ (H z)]
    (J : Readout (A W.index) H)

theorem polarized (h : MarkedAt m x p (outgoing A d W.index)
    (fun z v w ↦ inner ℂ (J z v) (J z w))) : ∃ w, PolarizedAt W J (m w) x := by
  obtain ⟨n,q,w,F,a,_,h⟩ := h
  exact ⟨w,PeriodGerm.polarized W J h (fun _ _ _ ↦ rfl)⟩

/-- Only the numerical rank of the actual image at the chosen point is
needed. This extracts regular columns, and does not require prescribing a
minor, horizontal lifts, or any analytic positivity witnesses. -/
theorem columns {Z : ModSh.{0,0,0} Y.X.𝒪} (j : Z.Hom N) (I : N.Sub)
    (hd : IsClosed E) (hj : j.range = I) [FiniteDimensional ℂ (H x)] {r : ℕ}
    (hr : r ≤ finrank ℂ (fibreSpan W.u J I x))
    (h : MarkedAt m x p (outgoing A d W.index) (fun z v w ↦ inner ℂ (J z v) (J z w))) :
    ∃ (w : U) (v : Fin r → Z.Raw), (∀ i, Z.RegAt x.val.val.support (v i)) ∧
      ColumnAt (m w) θ I r x.val.val (GramBound.matrix j W.u J v) x.val := by
  obtain ⟨w,hw⟩ := polarized m W J h
  exact ⟨w,columns_of_polarized j I W J hd hj x hr hw⟩
end MarkedAt
#print axioms MarkedAt.active_assembled
#print axioms MarkedAt.polarized
#print axioms MarkedAt.columns
end Positive.Active.Deng.BlockRead
end
