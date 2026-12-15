import EtaleRoots
import EtalePrime
import EtaleZmt
import EtaleUnit

namespace Q478.External

set_option maxHeartbeats 800000

variable {D S K : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [IsAlgClosed K]
    [CommRing S] [Algebra D S] [Algebra.Etale D S]

include K in
theorem etale_lift_at (P : Ideal S) [P.IsPrime] [P.LiesOver (IsLocalRing.maximalIdeal D)] :
    ∃ f : S →ₐ[D] D, ∀ x, algebraMap D S (f x) - x ∈ P := by
  obtain ⟨Q, hQP, hQ, hinj⟩ := etale_prime (D := D) P
  letI : Q.IsPrime := hQ
  obtain ⟨r, hr, hi, hpow⟩ := etale_zmt (D := D) P
  let π := Ideal.Quotient.mkₐ D Q
  obtain ⟨d, hd⟩ := etale_integral_image (K := K) (hi.map π)
  have hu := etale_unit P Q hQP hr hd
  have lift (x : S) : ∃ a : D, algebraMap D (S ⧸ Q) a = π x := by
    obtain ⟨m, hm⟩ := hpow x
    obtain ⟨b, hb⟩ := etale_integral_image (K := K) (hm.map π)
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (hu.pow m)
    refine ⟨c * b, ?_⟩
    rw [map_mul, hb, map_mul, map_pow, ← hd, ← map_pow, ← mul_assoc,
      ← map_mul, mul_comm c, hc, map_one, one_mul]
  choose f hf using lift
  let ψ : S →ₐ[D] D :=
    { toFun := f
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_add' := fun x y => hinj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun d => hinj (by
        change algebraMap D (S ⧸ Q) (f (algebraMap D S d)) = algebraMap D (S ⧸ Q) d
        rw [hf, π.commutes]) }
  refine ⟨ψ, fun x => hQP ?_⟩
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change π (algebraMap D S (f x) - x) = 0
  rw [map_sub, π.commutes, hf, sub_self]

include K in
theorem etale_lift (P : Ideal S) [P.IsPrime] [P.LiesOver (IsLocalRing.maximalIdeal D)] :
    Nonempty (S →ₐ[D] D) :=
  ⟨(etale_lift_at (D := D) (K := K) P).choose⟩

#print axioms etale_lift_at
#print axioms etale_lift
end Q478.External
