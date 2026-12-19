import PositiveBigPolynomial
import PositiveBigEvaluate
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Filter Topology
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)

theorem big_of_ratio_jacobian (d : ℕ) (hd : 0 < d)
    (s : X.Raw) (hs : (L^d).Reg s) (hn : X.atGen s ≠ 0)
    (t : Fin (dim X) → X.Raw) (ht : ∀ i, (L^d).Reg (t i))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : E → Fin (dim X) → ℂ) (x : E) (ha : AnalyticAt ℂ v x)
    (hj : Function.Surjective (fderiv ℂ v x))
    (h : ∀ᶠ y in 𝓝 x, ∃ u : X.pt ℂ, π.pt u = Sp.pt (RingHom.id ℂ) ∧
      ∀ i, ∃ z : X.Os u.support, X.toFn u.support z = X.atGen (t i) / X.atGen s ∧
        u.evalOs z = v y i) : Big L := by
  letI := π.spFn.toAlgebra
  apply big_of_independent_ratios π L d hd s hs hn t ht
  rw [algebraicIndependent_iff]
  intro P hP
  have hv : Filter.map v (𝓝 x) = 𝓝 (v x) :=
    ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hj)
  have van : ∀ᶠ w in 𝓝 (v x), MvPolynomial.eval w P = 0 := by
    rw [← hv, Filter.eventually_map]
    filter_upwards [h] with y hy
    obtain ⟨u,hu,hval⟩ := hy
    have hh := big_evaluate π u hu (fun i => X.atGen (t i) / X.atGen s) (v y) hval P hP
    simpa only [MvPolynomial.aeval_eq_eval] using hh
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp van
  exact poly_vanish_open P ho ⟨_,hx⟩ (fun _ hy => hU hy)

#print axioms big_of_ratio_jacobian
end Positive
