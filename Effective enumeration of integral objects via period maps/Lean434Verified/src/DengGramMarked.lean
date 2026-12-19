import DengMarkedAt
import DengCollarOrder

/-! # The determinant metric with point-dependent markings

Use the Hilbert quotient after a map of source sheaves.  This permits the
literal last step of a window, not only its adjacent quotients. Neither the
model of the period flag nor its marking has to be fixed across the sheet.
The local columns give the intrinsic weight of a single algebraic line.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular.GramBound
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler BlockRead GramImage
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 500000
set_option autoImplicit false
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P B C : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (b : P.Hom R.bundle)
    (q : P.Hom B) (hq : ∀ z, Surjective (q z)) (s : C.Hom B)

/-- The metric only sees the projection of a source vector. -/
def readAlong : Readout C (fun z : Off D ↦ ↥(relations R b q z)ᗮ) :=
  fun z ↦ (quotientRead R b q hq z).comp (s z.val)

local notation "J₀" => readAlong R b q hq s

theorem readAlong_slow {y : Z.ratPt} {v : C.Raw} (hv : C.RegAt y v) (a : Equation D y) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖(J₀) p (v p.val)‖) :=
  quotientRead_slow R b q hq (s.regAt hv) a

section Marked
variable [IsIntegral Z.X] [Smooth Z.π] {E N L K : ModSh.{0,0,0} Z.X.𝒪}
    {l t r : ℕ} {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Z.ratPt)} {d : AnalyticMaps A K}
    {θ : N.Hom (L.tensor K)} (W : Matched A d t θ) (u : (A W.index).Hom B)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {U : Type} (m : U → Model V) (p : ℤ)
    (j : E.Hom N) (S : N.Sub) (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
local notation "J₁" => readAlong R b q hq u
local notation "g₀" => plucker Z.π hE hr hN j
local notation "φ₀" => weight W.u (J₁) (g₀)
local notation "A₀" => (detLine Z.π hE hr)⁻¹

/-- A fibre rank test on the actual projected image now suffices for both
parts of the metric criterion.  No analytic basis is chosen on a stratum. -/
theorem marked_weight (hj : j.range = S) (hk : S ≤ θ.ker)
    (hi : ∀ x : Off D, r ≤ finrank ℂ (fibreSpan W.u (J₁) S x))
    (hm : ∀ x : Off D, MarkedAt m x p (outgoing A d W.index)
      (fun z v w ↦ inner ℂ ((J₁) z v) ((J₁) z w))) :
    (∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A₀)) (φ₀) y) ∧
      SlowAtEdge D (A₀) (φ₀) := by
  have cols := fun x : Off D ↦ MarkedAt.columns m W (J₁) j S R.snc.isClosed hj (hi x) (hm x)
  have hp (x : Off D) : 0 < density W.u (J₁) (g₀) x 1 := by
    obtain ⟨w,v,_,hc⟩ := cols x
    exact (frame_of_columns W.u (J₁) (g₀) x (volume hE hr v)
      (density_volume j W.u (J₁) hE hr hN v x) hc).2
  refine ⟨?_,slowAtEdge W.u (J₁) (g₀) R.snc.isClosed R.snc.isCartier
    (fun _ _ a _ hv ↦ readAlong_slow R b q hq u hv a) hp⟩
  intro y hy
  obtain ⟨w,v,hv,hc⟩ := cols ⟨y,hy⟩
  exact (gramAt_of_section W.u (J₁) (g₀) R.snc.isClosed hp ⟨y,hy⟩ (volume_reg hE hr hv)
    (density_volume j W.u (J₁) hE hr hN v) hc).good hk

#print axioms readAlong_slow
#print axioms marked_weight
end Marked
end Positive.Active.Deng.SatSingular.GramBound
end
