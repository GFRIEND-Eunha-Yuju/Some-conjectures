import Q476.AlgoChartAtlas
import Q476.AlgoBaseChange

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

/-- The original tuple carries the generic point into the input surface. -/
def PreservesSurface : Prop :=
  ∀ q ∈ E, ∃ n, q.toMv.IsHomogeneous n ∧
    eval (classes (coordinateMap E) F)
      (MvPolynomial.map ((coordinateMap E).comp C) q.toMv) = 0

theorem cross_image_zero {R : Type*} [CommRing R] [IsDomain R]
    {f g : Fin d → R} (generic : f ≠ 0) (cross : Cross f g)
    {Q : MvPolynomial (Fin d) R} {n : ℕ} (hom : Q.IsHomogeneous n)
    (vanish : eval f Q = 0) : eval g Q = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp generic
  change f i ≠ 0 at hi
  have scaled : f i • g = g i • f := by
    funext j
    change f i * g j = g i * f j
    rw [mul_comm, cross j i]
  have equality := congrArg (fun z => eval z Q) scaled
  change eval (f i • g) Q = eval (g i • f) Q at equality
  rw [hom.eval_smul, hom.eval_smul, vanish, mul_zero] at equality
  exact (mul_eq_zero.mp equality).resolve_left (pow_ne_zero n hi)

theorem mapped_chart_value (x : Fin d → L)
    (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* L)
    (factor : ∀ P, v (coordinateMap E P) = aeval x P)
    (G : Fin d → PolyExpr (Fin d) K) (i : Fin d) :
    v (classes (coordinateMap E) G i) = chartValue (mapChart (algebraMap K L) G) x i :=
  (factor (G i).toMv).trans (PolyExpr.value_baseChange (G i) x).symm

theorem chart_image_zero [DecidableEq K] [CharZero K] [Encodable K]
    (h : InputValid E F) (selfMap : PreservesSurface E F)
    (G : Fin d → PolyExpr (Fin d) K) (hG : G ∈ atlas E F h)
    (x : Fin d → L) (hx : ∀ q ∈ E, aeval x q.toMv = 0)
    (q : PolyExpr (Fin d) K) (hq : q ∈ E) :
    aeval (chartValue (mapChart (algebraMap K L) G) x) q.toMv = 0 := by
  letI : (equationIdeal E).IsPrime := h.prime
  obtain ⟨v, factor⟩ := cone_factor E x hx
  obtain ⟨n, hom, vanish⟩ := selfMap q hq
  have image := cross_image_zero h.generic (atlas_valid E F h G hG)
    (hom.map ((coordinateMap E).comp C)) vanish
  have transfer (Q : MvPolynomial (Fin d) K) :
      v (eval (classes (coordinateMap E) G) (MvPolynomial.map ((coordinateMap E).comp C) Q)) =
        aeval (chartValue (mapChart (algebraMap K L) G) x) Q := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.map_C, eval_C, RingHom.comp_apply, aeval_C]
      simpa only [aeval_C] using factor (C c)
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.map_X, eval_X, aeval_X, ha,
        mapped_chart_value E x v factor G i]
  rw [← transfer, image, map_zero]

end Q476.Algo.LocalCharts
