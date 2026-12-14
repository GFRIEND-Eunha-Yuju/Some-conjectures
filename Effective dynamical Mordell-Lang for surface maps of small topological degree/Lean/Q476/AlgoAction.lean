import Q476.AlgoSmall
import Q476.AlgoRationalCone

/-! Transfer the pullback of a computed chart back to the original
homogeneous tuple. A nonzero generic coordinate remains nonzero after
extension to the algebraic closure. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

theorem geometricIdeal_eq :
    geometricIdeal E = (equationIdeal E).map (MvPolynomial.map (algebraMap K (Closure.F K))) := by
  rw [geometricIdeal, equationIdeal, equationIdeal, Ideal.map_span]
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact ⟨t.toMv, ⟨t, ht, rfl⟩, (PolyExpr.toMv_mapCoeffs _ _).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, PolyExpr.toMv_mapCoeffs _ _⟩

theorem restrict_geometricIdeal (prime : (equationIdeal E).IsPrime)
    (p : MvPolynomial (Fin d) K)
    (hp : MvPolynomial.map (algebraMap K (Closure.F K)) p ∈ geometricIdeal E) :
    p ∈ equationIdeal E := by
  letI := prime
  suffices rad : p ∈ (equationIdeal E).radical by
    obtain ⟨n, hn⟩ := rad
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    rw [map_pow] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hz)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Closure.F K), mem_vanishingIdeal_iff]
  intro x hx
  have sub : geometricIdeal E ≤ RingHom.ker (eval x) := by
    rw [geometricIdeal_eq, Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.eval_map]
    exact hx q hq
  have hz := RingHom.mem_ker.mp (sub hp)
  rw [MvPolynomial.eval_map] at hz
  exact hz

theorem scale_of_cross {R : Type*} [Field R] {u v w : Fin d → R} {s : R}
    (good : u ≠ 0) (cross : Cross u v) (hs : s ≠ 0)
    (action : ∀ i, v i = s * w i) (j : Fin d) (unit : w j = 1) :
    ∃ r, r ≠ 0 ∧ ∀ i, u i = r * w i := by
  have rel (i : Fin d) : u i = u j * w i := by
    apply mul_left_cancel₀ hs
    have eq := cross j i
    rw [action, action, unit, mul_one] at eq
    exact eq.trans (by ac_rfl)
  refine ⟨u j, ?_, rel⟩
  intro h
  exact good (funext fun i => by rw [rel i, h, zero_mul]; rfl)

end Q476.Algo.LocalCharts
