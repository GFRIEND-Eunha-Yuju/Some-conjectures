import Q476.CurveEllipticSolver
import Q476.CurveEllipticRing

/-! Compute the bound and all point codes from rational enclosures. -/

namespace Q476.CurveEllipticInput

open WeierstrassCurve Q476.Algo Q476.CurveEllipticSolver

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {W : Affine K} [W.IsElliptic] [DecidableEq W.Point]

private theorem scale {h : ℝ} (h0 : 0 ≤ h) (a : RatInterval)
    (encloses : a.Encloses (Real.exp h)) :
    h ≤ (heightCode a (encloses.halting (Real.one_le_exp h0)) : ℝ) * Real.log 2 ∧
    (heightCode a (encloses.halting (Real.one_le_exp h0)) : ℝ) * Real.log 2 ≤ h + 2 := by
  simpa only [Nat.cast_one, one_mul] using heightCode_spec a
    (encloses.halting (Real.one_le_exp h0)) 1 h h0 (by simpa using encloses)

theorem error_nonnegative (W : Affine K) [W.IsElliptic] :
    0 ≤ CurveParallelogram.error W := by
  unfold CurveParallelogram.error
  exact add_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
    (CurveAddSubBound.bound_nonneg W)

def solve (u : W.Point → W.Point)
    (pullback : ∃ e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing,
      CurveEllipticRing.InducedBy e (fun Q => u Q - u 0))
    (a : W.Point → RatInterval)
    (pointBound : ∀ P, (a P).Encloses (Real.exp P.naiveHeight))
    (b : RatInterval)
    (coeffBound : b.Encloses (Real.exp (CurveParallelogram.error W)))
    (Q : W.Point) (target : Finset W.Point) :
    {l : List (ℕ × ℕ) // ∀ n, Covers l n ↔ u^[n] Q ∈ target} := by
  have translated : ∀ P, u^[12] P = P + u^[12] 0 := by
    obtain ⟨e, he⟩ := pullback
    exact CurveEllipticRing.translated_twelfth u (u 0) he
      (fun P => (sub_add_cancel (u P) (u 0)).symm)
  let code := fun P => heightCode (a P)
    ((pointBound P).halting (Real.one_le_exp (CurveParallelogram.nonneg W P)))
  have accurate : Accurate code :=
    fun P => scale (CurveParallelogram.nonneg W P) (a P) (pointBound P)
  let answer := (model u translated code accurate _
    (scale (error_nonnegative W) b coeffBound).1 Q target).solve
  exact ⟨answer.val, fun n => (answer.property n).trans (by simp)⟩

end Q476.CurveEllipticInput
