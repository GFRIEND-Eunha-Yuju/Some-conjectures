import Q474.Counter.SingleTarget
import Q474.Counter.RootHeight
import Q474.Counter.VariableFromMass

/-! The geometric input for a reduced hypersurface is expressed by lifts,
contacts and height comparisons. The simultaneous solver supplies the two
truncated inequalities. A height gap or a prime is never part of a lift. -/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta (Input Cut Patch)
open scoped NumberField Classical

namespace Q474.Counter

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]

structure RootLift (P Q : Problem) (Z : Set P.X) (W : Set Q.X) (C D : ℤ)
    (x c : ι → K) (z : ℤ) (m : ℕ) (scale : ℝ) (B E : ℕ) where
  p : Lift P
  q : Lift Q
  left_off : p.off Z
  right_off : q.off W
  places : Finset (FinPlace K)
  nonzero : z ≠ 0
  integral : ∀ v ∈ places, ∀ j, v.abv (c j) ≤ 1
  unit : ∀ v ∈ places, (Place.fin v).abvMax x = 1
  count : ℕ
  discrepancy : Fin count → ℝ
  multiplicity : Fin count → ℝ
  exceptionalHeight : Fin count → ℝ
  L : ℝ
  hL : 1 ≤ L
  comparison : ∀ i, multiplicity i ≤ L * discrepancy i
  effective : ∀ i, 0 ≤ exceptionalHeight i
  first : (∑ i, discrepancy i * exceptionalHeight i) ≤ P.hKD.height p.lift
  second : absoluteHeight x +
    (∑ i, (discrepancy i - multiplicity i) * exceptionalHeight i) ≤ Q.hKD.height q.lift
  contact₁ : p.count ≤ Real.log m
  contact₂ : q.count ≤ radical places (fun _ : Fin 1 => (z : K)) + Real.log m
  logCoeff : ℝ
  fixedCost : ℝ
  log_budget : scale * (2 * logCoeff) ≤ B
  fixed_budget : scale * (2 * (fixedCost + localCost (coeffError c))) ≤ E
  correction : L * Real.log m + (L - 1) * p.correction C + q.correction D ≤
    (1 / scale) * m + logCoeff * Real.log m + fixedCost

variable {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ}

theorem prime_of_lift (est : DoubleEstimate P Q Z W C D)
    {x c : ι → K} {z : ℤ} {m : ℕ} {scale : ℝ} {B E : ℕ}
    (d : RootLift P Q Z W C D x c z m scale B E)
    (hval : ∑ j, c j * x j = (z : K))
    (j l : ι) (hl : x l ≠ 0) (u : K) (hratio : x j / x l = u ^ m)
    (hscale : 0 < scale) (hslope : 4 ≤ scale * height u)
    (hcut : Q474.cutoff B E < m) : HasSimplePrime z := by
  have hs : 1 ≤ scale * (height u - 2 * (1 / scale)) := by
    rw [mul_sub, mul_left_comm scale (2 : ℝ)]
    have he : scale * (1 / scale) = 1 := by rw [mul_comm, div_mul_cancel₀ _ hscale.ne']
    rw [he]
    linarith only [hslope]
  exact single_target_prime est d.p d.q d.left_off d.right_off d.places x c
    _ z d.nonzero hval d.integral d.unit d.count d.discrepancy d.multiplicity
    d.exceptionalHeight d.L (Real.log m) d.hL d.comparison d.effective d.first d.second
    d.contact₁ d.contact₂ le_rfl j l hl u m (by omega) hratio (1 / scale)
    d.logCoeff d.fixedCost scale B E hcut hscale hs d.log_budget d.fixed_budget d.correction

end Q474.Counter
