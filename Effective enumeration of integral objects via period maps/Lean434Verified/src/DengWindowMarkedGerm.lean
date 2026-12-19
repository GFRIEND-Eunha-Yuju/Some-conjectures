import DengMarkedAt
import DengWindowFull

/-! # The actual metric at a window position

The pairing is pulled back along the specified projection. For an interior
point of the terminal image, identifying the Hermitian products suffices;
there is no need to identify the ambient Hilbert spaces of two presentations. -/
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

def WindowMarked (d : T.Arrows D) (i : Fin (l+2))
    (g : ∀ z : Off E, T.block i z.val → T.block i z.val → ℂ) : Prop :=
  MarkedAt (Y := Y) (P := T.block i) (B := T.block (prev i)) (K := logCotangent Y.π D)
    m x p (outgoing T.block (fun r ↦ (d r).glue) i) g

namespace WindowMarked
section
variable (s : D ⊆ E) (R S : Fin (l+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (src : ∀ i : Fin (l+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (l+1), T.block i.castSucc = S i) (t : Maps R S E)
    (u : ∀ i, ActiveLift (Y := Y) (P := R i) (B := S i) s (t i))
local notation "L₀" => combine s R S T src dst t u

theorem successor (i : Fin (l+1)) (hs : Surjective (src i x.val))
    (b : ∀ z : Off E, R i z.val → R i z.val → ℂ)
    (h : MarkedAt (Y := Y) (P := R i) (B := S i) (K := logCotangent Y.π D)
      m x p (u i).small.glue b) :
    WindowMarked m T x p (ActiveLift.smallArrows (T := T) (θ := (L₀).full) s (L₀).lifts)
      i.succ (fun z v w ↦ b z (src i z.val v) (src i z.val w)) :=
  MarkedAt.active_assembled (Y := Y) (R := R) (S := S) (T := T) (x := x)
    (p := p) m s src dst t u i hs (b := b) h
end

variable {m T x p} {k : ℕ} {N L : ModSh.{0,0,0} Y.X.𝒪}
    {θ : N.Hom (L.tensor (logCotangent Y.π D))} {d : T.Arrows D}
    (W : Matched T.block (fun i ↦ (d i).glue) k θ)
    {H : Off E → Type} [∀ z, NormedAddCommGroup (H z)] [∀ z, InnerProductSpace ℂ (H z)]
    (J : Readout (T.block W.index) H)
    {g : ∀ z : Off E, T.block W.index z.val → T.block W.index z.val → ℂ}

/-- Local equality, not an equality on the whole open sheet, is sufficient. -/
theorem compare (h : WindowMarked m T x p d W.index g)
    (he : ∀ᶠ y in 𝓝 x.val, ∀ (hy : y.val.support ∉ E) (v w : T.block W.index y),
      inner ℂ (J ⟨y,hy⟩ v) (J ⟨y,hy⟩ w) = g ⟨y,hy⟩ v w) :
    MarkedAt m x p (outgoing T.block (fun i ↦ (d i).glue) W.index)
      (fun z v w ↦ inner ℂ (J z v) (J z w)) := by
  obtain ⟨n,q,a,F,b,hq,hb⟩ := h
  refine ⟨n,q,a,F,b,hq,hb.chart,hb.centre,hb.lift,?_⟩
  filter_upwards [he,hb.metric] with y ey hy hz v w
  exact (ey hz v w).trans (hy hz v w)

theorem columns {Z : ModSh.{0,0,0} Y.X.𝒪} (j : Z.Hom N) (I : N.Sub)
    (hd : IsClosed E) (hj : j.range = I) [FiniteDimensional ℂ (H x)] {r : ℕ}
    (hr : r ≤ finrank ℂ (fibreSpan W.u J I x)) (h : WindowMarked m T x p d W.index g)
    (he : ∀ᶠ y in 𝓝 x.val, ∀ (hy : y.val.support ∉ E) (v w : T.block W.index y),
      inner ℂ (J ⟨y,hy⟩ v) (J ⟨y,hy⟩ w) = g ⟨y,hy⟩ v w) :
    ∃ (w : U) (v : Fin r → Z.Raw), (∀ i, Z.RegAt x.val.val.support (v i)) ∧
      ColumnAt (m w) θ I r x.val.val (GramBound.matrix j W.u J v) x.val :=
  MarkedAt.columns m W J j I hd hj hr (compare W J h he)

#print axioms successor
#print axioms compare
#print axioms columns
end WindowMarked
end Positive.Active.Deng.BlockRead
end
