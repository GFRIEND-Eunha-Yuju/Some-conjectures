import PositiveBigJacobian
import PositiveBigLocalRatio
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Filter Topology
namespace Positive
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)

theorem big_from_chart (d : ℕ) (hd : 0 < d)
    (s : X.Raw) (hs : (L^d).Reg s)
    (t : Fin (dim X) → X.Raw) (ht : ∀ i, (L^d).Reg (t i))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : E → X.pt ℂ) (x : E)
    (hu : ∀ᶠ y in 𝓝 x, π.pt (u y) = Sp.pt (RingHom.id ℂ) ∧ (u y).eval s ≠ 0)
    (ha : AnalyticAt ℂ (fun y i => (u y).eval (t i) / (u y).eval s) x)
    (hj : Function.Surjective (fderiv ℂ (fun y i => (u y).eval (t i) / (u y).eval s) x)) :
    Big L := by
  have hn := hu.self_of_nhds.2
  have hv : IsUnit (s (u x).support) :=
    (isUnit_map_iff (u x).evalOs _).mp (isUnit_iff_ne_zero.mpr hn)
  refine big_of_ratio_jacobian π L d hd s hs ((hs _).atGen_ne_zero hv) t ht _ x ha hj ?_
  filter_upwards [hu] with y hy
  exact ⟨u y,hy.1,fun i => big_local_ratio (u y) hs (ht i) hy.2⟩

#print axioms big_from_chart
end Positive
