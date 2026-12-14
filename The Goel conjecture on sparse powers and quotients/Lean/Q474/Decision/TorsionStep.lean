import Q474.Arithmetic.Torsion
import Q474.Decision.UniformPeriod
import Q474.Decision.SIntegerCriterion
import Mathlib.Algebra.Ring.GeomSum

namespace Q474.Decision

open NumberField

/-- Reduction modulo six kills no nontrivial root of unity. Thus the order of
every reduced root is at most the size of the residue ring. -/
def torsionStep (degree d : ℕ) : ℕ := d * (6 ^ degree).factorial

theorem torsionStep_primrec : Primrec₂ torsionStep :=
  Primrec₂.mk (Primrec.nat_mul.comp Primrec.snd
    (factorial_primrec.comp (Rational.pow_nat_primrec.comp (Primrec.const 6) Primrec.fst)))

theorem torsionStep_pos (degree : ℕ) {d : ℕ} (hd : 0 < d) :
    0 < torsionStep degree d := Nat.mul_pos hd (Nat.factorial_pos _)

theorem dvd_torsionStep (degree d : ℕ) : d ∣ torsionStep degree d := dvd_mul_right _ _

variable {K : Type*} [Field K] [NumberField K]

private theorem six_prime_absurd {p : ℕ} (hp : p.Prime)
    (h : (p : 𝓞 K) ∈ Ideal.span {(6 : 𝓞 K)}) : False := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  change Ideal.absNorm (Ideal.span {((6 : ℕ) : 𝓞 K)}) ∣
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) at hd
  rw [Ideal.absNorm_span_natCast, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h6 : 6 ∣ p ^ Module.finrank ℚ K := (dvd_pow_self 6 hn.ne').trans hd
  have h₂ := Nat.prime_two.dvd_of_dvd_pow ((show 2 ∣ 6 by decide).trans h6)
  have h₃ := Nat.prime_three.dvd_of_dvd_pow ((show 3 ∣ 6 by decide).trans h6)
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h₂
  rw [← he] at h₃
  exact (by decide : ¬ 3 ∣ 2) h₃

theorem six_torsion_injective (x : 𝓞 K) (hx : IsOfFinOrder x)
    (he : Ideal.Quotient.mk (Ideal.span {(6 : 𝓞 K)}) x = 1) : x = 1 := by
  by_contra hn
  obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
  let y := x ^ (orderOf x / p)
  have ho : orderOf y = p := orderOf_pow_orderOf_div hx.orderOf_pos.ne' hp'
  have hy : y ≠ 1 := mt orderOf_eq_one_iff.mpr (ho ▸ hp.ne_one)
  have hpow : y ^ p = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hsum : ∑ i ∈ Finset.range p, y ^ i = 0 := by
    have h := geom_sum_mul y p
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hy)
  have hr := congrArg (Ideal.Quotient.mk (Ideal.span {(6 : 𝓞 K)})) hsum
  apply six_prime_absurd (K := K) hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  simpa [map_sum, y, he] using hr

theorem torsionStep_kills (d : ℕ) (x : Kˣ) (hx : IsOfFinOrder x) :
    x ^ torsionStep (Module.finrank ℚ K) d = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have he : (x : K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  let y : 𝓞 K := ⟨(x : K), IsIntegral.of_pow hn (by rw [he]; exact isIntegral_one)⟩
  have hy : y ^ n = 1 := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap (𝓞 K) K (y ^ n) = algebraMap (𝓞 K) K 1
    rw [map_pow, map_one]
    exact he
  let I := Ideal.span {(6 : 𝓞 K)}
  let f := Ideal.Quotient.mk I
  have hne : I ≠ ⊥ := Submodule.span_singleton_eq_bot.mp.mt (by norm_num)
  let : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hne
  have hc : Nat.card (𝓞 K ⧸ I) = 6 ^ Module.finrank ℚ K := by
    change Ideal.absNorm (Ideal.span {((6 : ℕ) : 𝓞 K)}) = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hf : IsOfFinOrder (f y) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hy, map_one]⟩
  have hd : orderOf (f y) ∣ torsionStep (Module.finrank ℚ K) d :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hf.orderOf_pos (orderOf_le_card.trans hc.le)) d
  have ht : y ^ torsionStep (Module.finrank ℚ K) d = 1 := by
    apply six_torsion_injective
    · exact isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by rw [pow_right_comm, hy, one_pow]⟩
    · rw [map_pow]
      exact orderOf_dvd_iff_pow_eq_one.mp hd
  have ht' := congrArg (algebraMap (𝓞 K) K) ht
  rw [map_pow, map_one] at ht'
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact ht'

end Q474.Decision
