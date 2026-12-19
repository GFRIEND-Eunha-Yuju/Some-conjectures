import DengImageDet
import DengTorsionDet
import DengSmoothMetric

/-! # A strict determinant inequality on the actual contraction sheaf

One rational slope strictly below the available rank is enough. The line in the
inequality is the double dual of the torsion-free top wedge of the image. Its
map, rank and nonvanishing are not part of the input. No assertion is made that
the Hodge metric is smooth on a compactification.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Slope
variable {X : Scheme.{0}} [IsIntegral X] {A L : X.Line} {r b d : ℕ}

omit [IsIntegral X] in
/-- The remaining fraction of the twist is positive; the determinant may itself
be positive. In the application `r` is the rank at the generic point. -/
theorem residual_of_slope (hs : b < r * d)
    (hm : Big (A ^ (r * d - b) * (A ^ b / L ^ d))) : Big (A ^ r / L) := by
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hs.le, pow_mul, ← div_pow] at hm
  exact hm.of_pow (Nat.pos_of_ne_zero (fun h => by simp [h] at hs))

theorem residual_of_qEff (hA : Big A) (hs : b < r * d) (h : QEff (A ^ b / L ^ d)) :
    Big (A ^ r / L) :=
  residual_of_slope hs ((hA.pow (Nat.sub_pos_of_lt hs)).mul_qEff h)

theorem residual_of_approximable (hA : Big A) (hs : b < r * d)
    (h : Approximable (A ^ b / L ^ d)) : Big (A ^ r / L) := by
  have hg := h.big_mul_pow (hA.pow (Nat.sub_pos_of_lt hs)) 1
  rw [pow_one] at hg
  exact residual_of_slope hs hg

/-- On a projective integral model the strict effective test is also necessary.
In fact a witness leaving *one* full twist already suffices. -/
theorem residual_iff_eff [CompactSpace X] [QuasiSeparatedSpace X]
    (hA : Big A) (hr : 0 < r) :
    Big (A ^ r / L) ↔ ∃ d b : ℕ, b < r * d ∧ Eff (A ^ b / L ^ d) := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := h.exists_eff_div A
    have hp := Nat.mul_pos hr hd
    refine ⟨d, r*d-1, by omega, ?_⟩
    rw [div_pow, ← pow_mul, div_right_comm] at he
    rwa [show r*d = (r*d-1)+1 from (Nat.sub_add_cancel hp).symm, pow_succ,
      mul_div_cancel_right] at he
  · rintro ⟨d,b,hs,he⟩
    exact residual_of_slope hs ((hA.pow (Nat.sub_pos_of_lt hs)).mul_eff he)
end Slope

section Slice
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} [Smooth π] [IsProjective π]
    {A : X.Line} {K : ModSh.{0,0,0} X.𝒪} {k : ℕ}
    (hM : (power (cotangent π) k).VB) (u : A.toMod.Hom (K.tensor (power (cotangent π) k)))

theorem big_of_slice_residual (h : Big (A ^ sliceRank hM u / sliceDetLine π hM u)) :
    Big (canonical π) :=
  big_of_slice_det_map hM u (sliceDetMap π hM u) (sliceDetMap_ne π hM u) h

theorem big_of_slice_slope (hA : Big A) {b d : ℕ} (hs : b < sliceRank hM u * d)
    (h : Approximable (A ^ b / (sliceDetLine π hM u) ^ d)) : Big (canonical π) :=
  big_of_slice_residual hM u (residual_of_approximable hA hs h)

/-- No auxiliary map to a chosen line is needed, even for a non-saturated image. -/
theorem big_of_slice_approximable (hA : Big A) {a : A.toMod (genericPoint X)}
    (ha : u (genericPoint X) a ≠ 0) (h : Approximable (sliceDetLine π hM u)⁻¹) :
    Big (canonical π) :=
  big_of_slice_bound hM u hA ha (KernelBound.of_exterior_map (sliceDetMap π hM u)
    (sliceDetMap_ne π hM u) h)
end Slice

/-- A smooth metric test with a rational loss of twist, not necessarily a
seminegative metric on the uncorrected determinant. -/
theorem big_of_slice_metric_slope (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] [IsIntegral X.X]
    {A : X.X.Line} {K : ModSh.{0,0,0} X.X.𝒪} {k : ℕ}
    (hM : (power (cotangent X.π) k).VB)
    (u : A.toMod.Hom (K.tensor (power (cotangent X.π) k))) (hA : Big A)
    {b d : ℕ} (hs : b < sliceRank hM u * d) {ω : KForm (X.pt cxPt)}
    (h : SmoothMetric.Weak (X.holLine cxPt (A ^ b / (sliceDetLine X.π hM u) ^ d)) ω) :
    Big (canonical X.π) :=
  big_of_slice_slope hM u hA hs (SmoothMetric.approximable_of_weak X cxPt h)

#print axioms residual_of_qEff
#print axioms residual_of_approximable
#print axioms residual_iff_eff
#print axioms big_of_slice_residual
#print axioms big_of_slice_slope
#print axioms big_of_slice_approximable
#print axioms big_of_slice_metric_slope
end Positive.Active.Deng
end
