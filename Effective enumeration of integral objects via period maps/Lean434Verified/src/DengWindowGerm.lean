import DengWindowTransport
import DengGramImage

/-! # One common period germ for the active arrow and the quotient pairing

The same local branch is used for the contraction at the centre and the
section lifts on the neighbourhood.  Pullback is along an actual sheaf map;
only its stalk at the centre must be onto. -/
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
local notation "Ω₀" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) K

/-- The pairing is prescribed on the whole open stratum. The chart is local. -/
structure PeriodGerm (x : Off E) (q : Y.ratPt → Cn n) (F : Cn n → Flag M) (p : ℤ)
    (a : ∀ z : Y.ratPt, P z →ₛₗ[fibreEval z] V) (t : P.Hom (B.tensor Ω₀))
    (g : ∀ z : Off E, P z.val → P z.val → ℂ) : Prop where
  chart : HolAt q x.val
  centre : ContractAt F (q x.val) p (a x.val) t
  lift : ∀ s : P.Raw, P.RegAt x.val s → ∃ f, IsSection (fun z ↦ (F z).fil) (q x.val) p f ∧
    ∀ᶠ z in 𝓝 x.val, a z (s z) = (F (q z)).Q p (f (q z))
  metric : ∀ᶠ z in 𝓝 x.val, ∀ (hz : z.val.support ∉ E) (v w : P z),
    g ⟨z,hz⟩ v w = (sg p : ℂ) * M.h (a z v) (a z w)

namespace PeriodGerm
variable {x : Off E} {q : Y.ratPt → Cn n} {F : Cn n → Flag M} {p : ℤ}
    {a : ∀ z : Y.ratPt, P z →ₛₗ[fibreEval z] V}
    {g : ∀ z : Off E, P z.val → P z.val → ℂ}

variable {C : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
theorem transport (s : Q.Hom P) (hs : Surjective (s x.val)) (e : C = B)
    (u : LocalArrow P (B.tensor Ω₀)) (hu : PeriodGerm x q F p a u.glue g) :
    PeriodGerm x q F p (fun z ↦ (a z).comp (s z))
      ((u.precompose s).retarget (congrArg (fun N ↦ ModSh.tensor N Ω₀) e)).glue
      (fun z v w ↦ g z (s z.val v) (s z.val w)) :=
  by
    refine ⟨hu.chart, ContractAt.transport s hs e u hu.centre, ?_, ?_⟩
    · intro f hf
      exact hu.lift (fun z ↦ s z (f z)) (s.regAt hf)
    · exact hu.metric.mono fun z hz h₁ v w ↦ hz h₁ (s z v) (s z w)

variable {l : ℕ} {R S : Fin (l+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {T : AnalyticFlag Y l}
    (src : ∀ i : Fin (l+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (l+1), T.block i.castSucc = S i) (u : Maps R S D)

theorem assembled (i : Fin (l+1)) (hs : Surjective (src i x.val))
    {c : ∀ z : Y.ratPt, R i z →ₛₗ[fibreEval z] V} {b : ∀ z : Off E, R i z.val → R i z.val → ℂ}
    (h : PeriodGerm x q F p c (u i).glue b) :
    PeriodGerm x q F p (fun z ↦ (c z).comp (src i z))
      (outgoing T.block (fun j ↦ (assemble R S D T src dst u j).glue) i.succ)
      (fun z v w ↦ b z (src i z.val v) (src i z.val w)) :=
  transport (src i) hs (dst i) (u i) h

variable {k : ℕ} {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps A K}
    {N L : ModSh.{0,0,0} Y.X.𝒪} {θ : N.Hom (L.tensor K)} (W : Matched A d k θ)
    {H : Off E → Type} [∀ z, NormedAddCommGroup (H z)] [∀ z, InnerProductSpace ℂ (H z)]

theorem polarized (J : Readout (A W.index) H)
    {c : ∀ z : Y.ratPt, A W.index z →ₛₗ[fibreEval z] V}
    {b : ∀ z : Off E, A W.index z.val → A W.index z.val → ℂ}
    (h : PeriodGerm x q F p c (outgoing A d W.index) b)
    (he : ∀ z v w, inner ℂ (J z v) (J z w) = b z v w) : PolarizedAt W J M x := by
  refine ⟨n,q,F,p,c,h.chart,h.centre.horizontal,?_,h.lift,?_⟩
  · intro v
    obtain ⟨t,ht⟩ := h.centre.direction v
    exact ⟨t,fun w ↦ (ht w).symm⟩
  · exact h.metric.mono fun z hz ho v w ↦ (he ⟨z,ho⟩ v w).trans (hz ho v w)
end PeriodGerm
#print axioms PeriodGerm.transport
#print axioms PeriodGerm.assembled
#print axioms PeriodGerm.polarized
end Positive.Active.Deng.BlockRead
end
