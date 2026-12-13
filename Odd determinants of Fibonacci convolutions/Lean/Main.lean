import Seq408
import Shift408
import Init408
import Minor408
import Inv408
import Transfer408

namespace Q408
open Matrix

theorem hoggatt_bicknell_johnson (r : ℕ) (n : ℤ) :
    (Matrix.of fun i j : Fin (2*r+1) => a r (n+2*r-i.val-j.val)).det =
      (-1 : ℚ)^((r : ℤ)*(n+1)) * a r n := by
  obtain ⟨S,hS,ht⟩ := shift r (a r) (recu r)
  have hd := det0 r (a r) (ini r)
  have hu : IsUnit (T r (a r) 0).det := by rw [hd]; simp
  have hs : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (by rw [hS]; simp)
  have hf : (T r (a r) n).det = ((-1 : ℚ)^(r+1))^(n+1) := by
    apply detShift (fun i => (T r (a r) i).det) _ _ (by simp) hd
    intro i
    rw [← hS, ← Matrix.det_mul, ht]
  let U := (T r (a r) 0)⁻¹
  have hright : T r (a r) n * (U * T r (a r) (-n) * U) = 1 := by
    rw [← mul_assoc, ← mul_assoc, translate (T r (a r)) S U ht
      (fun _ _ h => hs.mul_right_inj.mp h) (Matrix.mul_nonsing_inv _ hu), add_neg_cancel]
    exact Matrix.mul_nonsing_inv _ hu
  have hadj : (T r (a r) n).adjugate =
      (T r (a r) n).det • (U * T r (a r) (-n) * U) := by
    calc
      _ = (T r (a r) n).adjugate * (T r (a r) n * (U * T r (a r) (-n) * U)) := by rw [hright, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [minor, hadj, Matrix.smul_apply, smul_eq_mul, hf]
  unfold U
  rw [corner r _ (ini r) hu, reflect]
  have he : (-1 : ℚ)^(2*(n+(r : ℤ)+2)) = 1 := by rw [_root_.zpow_mul]; norm_num
  rw [← zpow_natCast, ← zpow_natCast (-1 : ℚ) (r+1), ← zpow_natCast (-1 : ℚ) (r+2),
      ← _root_.zpow_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← _root_.zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
      ← _root_.zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← _root_.zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  push_cast
  rw [show (r : ℤ) + (r+1)*(n+1) + (r+2) + (n+1) = r*(n+1) + 2*(n+r+2) by ring,
    _root_.zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), he, mul_one]
#print axioms hoggatt_bicknell_johnson
end Q408
