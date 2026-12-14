import Q474.Counter.PowerGroup
import Mathlib.NumberTheory.NumberField.Units.Basic

/-! Use the order of the roots of unity in the number field for the common step. -/

namespace Q474.Counter

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem torsionOrder_kills (y : Kˣ) (hy : IsOfFinOrder y) :
    y ^ NumberField.Units.torsionOrder K = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have he : (y : K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hint : IsIntegral ℤ (y : K) := IsIntegral.of_pow hn (by rw [he]; exact isIntegral_one)
  let z : 𝓞 K := ⟨(y : K), hint⟩
  have hz : z ^ n = 1 := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap (𝓞 K) K (z ^ n) = algebraMap (𝓞 K) K 1
    rw [map_pow, map_one]
    exact he
  let u := _root_.Units.ofPowEqOne z n hz hn.ne'
  have htor : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn, _root_.Units.pow_ofPowEqOne hz hn.ne'⟩
  have hu := NumberField.Units.pow_torsionOrder_eq_one K htor
  have hc := congrArg (fun v : (𝓞 K)ˣ => algebraMap (𝓞 K) K (v : 𝓞 K)) hu
  simp only [_root_.Units.val_pow_eq_pow_val, _root_.Units.val_one, map_pow, map_one] at hc
  apply _root_.Units.ext
  rw [_root_.Units.val_pow_eq_pow_val, _root_.Units.val_one]
  exact hc

end Q474.Counter
