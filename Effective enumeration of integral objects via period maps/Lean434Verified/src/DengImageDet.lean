import DengImageSheaf
import DengWedgeBlocks
import DengSingleSlope

/-! # A determinant test on the actual contracted image

Only a single exterior form on the image is used. Its restriction to the generic
stalk need not extend to the whole kernel. No reflexivity, local freeness or
saturation of the image is assumed. This is an algebraic reduction and does
not assert any curvature or positivity bound for an arbitrary Higgs field.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {H L : X.Line} {K M : ModSh.{0,0,0} X.𝒪}
  {k d r : ℕ}
local notation "η" => genericPoint X

/-- The two possible determinant estimates yield the same *single* test on
this image; no test on its ambient sheaf is required. -/
theorem slice_test_of_bound (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) (hH : Big H)
    (hs : KernelBound (sliceSheaf hM u) (sliceRank hM u)) :
    ∃ b : ℕ, 0 < b ∧ ∃ φ : KernelForm (sliceSheaf hM u) (sliceRank hM u) (2*b) (H^b),
      φ η ≠ 0 := by
  cases hs with
  | forms h => exact h H hH 2 (by decide)
  | @into B hB v hv hb =>
    obtain ⟨f,hf⟩ := exterior_of_comparison hM u hB v hv
    have hq : QEff (H / B.detLine ^ 2) := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact (hb.big_mul_pow hH 2).qEff
    obtain ⟨b,hb',he⟩ := hq
    rw [div_pow, ← pow_mul] at he
    exact ⟨b,hb',KernelForm.of_effective_twist f hf he⟩

omit [IsIntegral X] in
/-- Passing from the degree `2b` test on a positive-rank image to the ordinary
inputs leaves the strictly positive exponent `r(2b)-b`. -/
theorem big_twist_of_rank (hH : Big H) (hr : 0 < r) {b : ℕ} (hb : 0 < b) :
    Big (H ^ (r * (2*b)) / H^b) := by
  have h : b < r * (2*b) := lt_of_lt_of_le (by omega : b < 2*b) (Nat.le_mul_of_pos_left _ hr)
  rw [show r * (2*b) = r * (2*b) - b + b from (Nat.sub_add_cancel h.le).symm, pow_add, mul_div_cancel_right]
  exact hH.pow (Nat.sub_pos_of_lt h)

variable {π : X ⟶ Sp ℂ} [IsProjective π] [Smooth π]
  (hM : (power (cotangent π) k).VB) (u : H.toMod.Hom (K.tensor (power (cotangent π) k)))

/-- Arbitrary rank and degree; the only positivity required here is the
bigness of the residual twist, not of the determinant dual. -/
theorem big_of_slice_exterior (φ : KernelForm (sliceSheaf hM u) r d L)
    (hn : φ η ≠ 0) (h : Big (H^(r*d) / L)) : Big (canonical π) := by
  obtain ⟨ψ,hψ⟩ := multi_of_kernelForm φ hn
  obtain ⟨g,hg⟩ := tensor_of_slice_form hM u ψ hψ
  let e := powerBlocks (cotangent π) k (r*d)
  exact big_of_ordinary_tensor_arc h (e.toHom.comp g) ((e η).map_ne_zero_iff.mpr hg)

/-- A single nonzero determinant map suffices. Its target may be positive
provided it consumes strictly less than the available twist. -/
theorem big_of_slice_det_map (f : ((sliceSheaf hM u).exterior r).Hom L.toMod)
    (hf : f ≠ 0) (h : Big (H^r / L)) : Big (canonical π) := by
  obtain ⟨φ,hφ⟩ := KernelForm.of_effective_twist (d := 1) (T := L) f hf
    (by rw [pow_one, div_self']; exact eff_one)
  exact big_of_slice_exterior hM u φ hφ (by rwa [mul_one])

/-- Applies in particular to a determinant with approximable inverse. -/
theorem big_of_slice_bound (hH : Big H) {a : H.toMod η} (ha : u η a ≠ 0)
    (hs : KernelBound (sliceSheaf hM u) (sliceRank hM u)) : Big (canonical π) := by
  obtain ⟨_,hb,φ,hφ⟩ := slice_test_of_bound hM u hH hs
  exact big_of_slice_exterior hM u φ hφ (big_twist_of_rank hH (sliceRank_pos hM u ha) hb)

#print axioms slice_test_of_bound
#print axioms big_twist_of_rank
#print axioms big_of_slice_exterior
#print axioms big_of_slice_det_map
#print axioms big_of_slice_bound
end Positive.Active.Deng
end
