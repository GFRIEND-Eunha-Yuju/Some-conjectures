import Mathlib

open Filter Topology
namespace Positive

theorem poly_vanish_open {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ)
    {U : Set (ι → ℂ)} (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨x,hx⟩ := hne
  have he : (fun y => MvPolynomial.eval y p) =ᶠ[𝓝 x]
      (fun y => MvPolynomial.eval y (0 : MvPolynomial ι ℂ)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (h y hy).trans (map_zero (MvPolynomial.eval y)).symm
  have hall := (AnalyticOnNhd.eval_mvPolynomial p).eq_of_eventuallyEq
    (AnalyticOnNhd.eval_mvPolynomial (0 : MvPolynomial ι ℂ)) he
  exact MvPolynomial.funext (congrFun hall)

#print axioms poly_vanish_open
end Positive
