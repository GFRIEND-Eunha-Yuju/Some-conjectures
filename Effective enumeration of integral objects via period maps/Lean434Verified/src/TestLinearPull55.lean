import TestValDescent55
import TestGrowth55Compare
import TestHigher52MorseGG

/-! Upper bound on the top cut of a birational pullback.  Very ampleness
is used downstairs only; upstairs the Morse estimate needs global generation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Positive.Active.Deng.Higher52 Positive.Active.Deng.Growth55
namespace Positive.Active.Deng.LinearPull55
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper

variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {U : X.Line}

/-- The trivial last entry contributes no mixed term, also when `d = 0`. -/
theorem mixedCut_one [Nonempty X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (A : X.Line) : mixedCut π d A 1 = 0 := by
  let xs := List.replicate d A
  have hx : xs.length = d := List.length_replicate ..
  have p : ((1 : X.Line) :: xs).Perm (xs ++ [1]) := by
    simpa only [List.append_nil] using perm_front (1 : X.Line) xs []
  exact (cutInt_perm hp (by rw [List.length_cons, hx]) p).symm.trans (cutInt_one hp hx)

variable [IsIntegral X] [IsProjective π] [Smooth π]

/-- The top difference on a very ample ray is nonnegative in any dimension. -/
theorem selfCut_nonneg (hp : Numerical.Pure π d) (hu : U.IsVeryAmple π) :
    0 ≤ selfCut π d U := by
  apply (selfCut_leading hp hu).nonneg
  exact Eventually.of_forall fun t ↦ by rw [hd_eq]; exact Int.natCast_nonneg _

/-- The top self-intersection of the pullback cannot exceed that on the base. -/
theorem selfCut_pull_le [IsIntegral Y] (f : Y ⟶ X)
    [IsProjective (f ≫ π)] [Smooth (f ≫ π)] (hf : Birat f)
    (hp : Numerical.Pure π (d+1)) (hy : Numerical.Pure (f ≫ π) (d+1))
    (hu : U.IsVeryAmple π) :
    selfCut (f ≫ π) (d+1) (f.lineMap U) ≤ selfCut π (d+1) U := by
  have := IsProper.of_comp f π
  have he (t : ℤ) : hd (f ≫ π) ((f.lineMap U)^t) = hd π (U^t) := by
    rw [← map_zpow, hd_eq, hd_eq, h0_birat π hf]
  by_contra! hlt
  -- The cuts are integers: the halfway step above the base cut is strictly below
  -- the supposed upstairs cut. Use denominator two throughout, without division.
  let a := 2 * selfCut π (d+1) U + 1
  have gap : a < 2 * (selfCut (f ≫ π) (d+1) (f.lineMap U) -
      (d+1 : ℤ) * mixedCut (f ≫ π) d (f.lineMap U) 1) := by
    rw [mixedCut_one hy, mul_zero, sub_zero]
    dsimp only [a]
    omega
  have hm := morse_power hy (hu.globallyGenerated.pull f) (H := (1 : Y.Line))
    LineBundle.globallyGenerated_one (by decide : (0 : ℤ) < 2) gap 1
  let F := ((d+1).factorial : ℤ)
  have hF : 0 < F := by
    dsimp only [F]
    exact_mod_cast Nat.factorial_pos (d+1)
  -- Descent makes the difference eventually nonnegative downstairs, but its
  -- top finite difference is exactly minus the factorial.
  have hn : 0 ≤ 2*F*selfCut π (d+1) U - a*F := by
    apply (((selfCut_leading hp hu).mul (2*F)).sub ((leading_pow (d+1)).mul a)).nonneg
    filter_upwards [hm] with t ht
    rw [div_one, mul_one, he t] at ht
    exact sub_nonneg.mpr ht.le
  have e : 2*F*selfCut π (d+1) U - a*F = -F := by dsimp only [a]; ring
  rw [e] at hn
  exact (neg_neg_of_pos hF).not_ge hn

end Positive.Active.Deng.LinearPull55
end
