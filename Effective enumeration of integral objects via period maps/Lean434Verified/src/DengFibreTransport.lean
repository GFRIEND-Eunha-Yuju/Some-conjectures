import DengFibrePair
import DengWindowAssembly

/-! # Contraction on the actual block of a consecutive window

The source change can be a quotient map. Surjectivity, not injectivity,
is the exact property used in transporting the statement about the span.
The contraction identity itself uses only the map on stalks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular AlgebraicBlocks HodgeAdapter SelectedFrame.SectionModel.Consecutive
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n r : ℕ} {F : Cn n → Flag M} {z : Cn n} {p : ℤ}
    {Y : SchFT ℂ} {x : Y.ratPt} {P Q B C : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {K : ModSh.{0,0,0} Y.X.𝒪}
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) K

/-- A contraction test, at a specified period germ and a specified source readout. -/
structure ContractAt (F : Cn n → Flag M) (z : Cn n) (p : ℤ)
    (a : P x →ₛₗ[fibreEval x] V) (t : P.Hom (B.tensor Ω)) : Prop where
  horizontal : Horizontal (fun y ↦ (F y).fil) z
  span : Submodule.span ℂ (Set.range a) = (F z).grade p
  direction : ∀ v : Cn n, ∃ d : (B.tensor Ω) x →ₛₗ[fibreEval x] V,
    ∀ u, d (t x u) = lowering F z v (a u)

namespace ContractAt
variable {a : P x →ₛₗ[fibreEval x] V} {t : P.Hom (B.tensor ((Y.π.anHolMap cxPt).pullMod K))}
    (h : ContractAt F z p a t)

include h in
theorem mem (u : P x) : a u ∈ (F z).grade p := by
  rw [← h.span]
  exact Submodule.subset_span ⟨u,rfl⟩

include h in
theorem pull (s : Q.Hom P) (hs : Surjective (s x)) :
    ContractAt F z p (a.comp (s x)) (t.comp s) := by
  refine ⟨h.horizontal,?_,fun v ↦ ?_⟩
  · have he : Set.range (a.comp (s x)) = Set.range a := hs.range_comp a
    rw [he,h.span]
  · obtain ⟨d,hd⟩ := h.direction v
    exact ⟨d,fun u ↦ hd (s x u)⟩

theorem transport (s : Q.Hom P) (hs : Surjective (s x)) (e : C = B)
    (u : LocalArrow P (B.tensor Ω)) (hu : ContractAt F z p a u.glue) :
    ContractAt F z p (a.comp (s x))
      ((u.precompose s).retarget (congrArg (fun N ↦ ModSh.tensor N Ω) e)).glue := by
  subst C
  have hglue : (u.precompose s).glue = u.glue.comp s :=
    ModSh.Hom.ext (funext fun y ↦ LinearMap.ext fun w ↦ u.precompose_glue s y w)
  change ContractAt F z p (a.comp (s x)) (u.precompose s).glue
  rw [hglue]
  exact hu.pull s hs

variable {l : ℕ} {D : Set Y.X} {R S : Fin (l+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {T : AnalyticFlag Y l} (src : ∀ i : Fin (l+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (l+1), T.block i.castSucc = S i) (u : Maps R S D)

theorem assembled (i : Fin (l+1)) (hs : Surjective (src i x))
    {b : R i x →ₛₗ[fibreEval x] V} (hu : ContractAt F z p b (u i).glue) :
    ContractAt F z p (b.comp (src i x))
      (outgoing T.block (fun j ↦ (assemble R S D T src dst u j).glue) i.succ) :=
  transport (src i) hs (dst i) (u i) hu
end ContractAt

variable {l k : ℕ} {E N : ModSh.{0,0,0} Y.X.𝒪}
  {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps A K}
  {θ : E.Hom (N.tensor K)} (W : Matched A d k θ) {S : E.Sub}
  {T : Type} [TopologicalSpace T] [Plots T] {y : T}
  {G : T → Matrix (Fin r) (Fin r) ℂ} {q : T → Cn n} {u : Fin r → Cn n → V}

theorem Matched.analytic_of_contract (hv : E.VB) (hq : HolAt q y)
    {a : A W.index x →ₛₗ[fibreEval x] V}
    (hc : ContractAt F (q y) p a (outgoing A d W.index))
    (hu : ∀ i, IsSection (fun t ↦ (F t).fil) (q y) p (u i))
    (hi : LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))))
    (hm : ∀ i, (F (q y)).Q p (u i (q y)) ∈ Submodule.span ℂ
      (a '' (localImage W.u x S : Set (A W.index x))))
    (he : ∀ᶠ t in 𝓝 y, G t = cols F p u (q t)) : W.AnalyticAtPoint M S r x G y :=
  W.analytic_of_fibre hv hq hc.horizontal hu hi a hc.mem hc.direction hm he

#print axioms ContractAt.pull
#print axioms ContractAt.transport
#print axioms ContractAt.assembled
#print axioms Matched.analytic_of_contract
end Positive.Active.Deng.BlockRead
end
