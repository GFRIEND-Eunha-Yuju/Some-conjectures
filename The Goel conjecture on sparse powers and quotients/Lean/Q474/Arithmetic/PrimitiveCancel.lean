import Q474.Arithmetic.HadamardBound

namespace Q474.Arithmetic
open MonoidAlgebra
open scoped Classical
variable {K ι : Type} [Field K] [Fintype ι]
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem primitive_scalar_cancel {P D : R} (hD : D ≠ 0)
    (hprim : ∀ c : Polynomial K, single (1 : Λ) c ∣ D → IsUnit c)
    {c : Polynomial K} (hc : c ≠ 0) (hd : D ∣ single (1 : Λ) c * P) : D ∣ P := by
  by_contra hn
  have hP : P ≠ 0 := fun he => hn (he.symm ▸ dvd_zero _)
  letI := Decision.laurent_polynomial_ufd K ι
  obtain ⟨n,p,e,f,u,a,hu,ha,hp,hdis,_,he,hf,hdiv⟩ := Decision.joint_factors hD hP
  obtain ⟨i,hi⟩ := not_forall.mp (mt hdiv.mpr hn)
  have hex := lt_of_not_ge hi
  have hpd : p i ∣ D := by
    rw [he]
    apply dvd_mul_of_dvd_right
    exact (dvd_pow_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt hex))).trans
      (Finset.dvd_prod_of_mem (fun j => p j ^ e j) (Finset.mem_univ i))
  have hs := primitive_factor_support (hp i) hpd hprim
  obtain ⟨b,hb⟩ := hd
  rw [he,hf] at hb
  exact genuine_not_dvd_single _ hs _ _ hc
    (hadamard_excess_dvd_multiplier p f e a u _ b i (hp i)
      (fun h => (hp i).not_dvd_one (h.trans ha.dvd))
      (fun j hj h => hdis i j hj.symm ((hp i).irreducible.associated_of_dvd
        (hp j).irreducible h)) hex hb)

theorem replace_scalar_content [NormalizedGCDMonoid (Polynomial K)] {P Q : R}
    (hQ : Q ≠ 0) {c : Polynomial K} (hc : c ≠ 0) (hd : Q ∣ single (1 : Λ) c * P) :
    Q ∣ single (1 : Λ) (coefficientContent Q) * P := by
  obtain ⟨D,he,hprim⟩ := primitive_part hQ
  have hD : D ≠ 0 := fun h => hQ (by rw [he,h,mul_zero])
  have hd' : D ∣ Q := by rw [he]; exact dvd_mul_left _ _
  have hp := primitive_scalar_cancel hD hprim hc (hd'.trans hd)
  conv => lhs; rw [he]
  exact mul_dvd_mul_left _ hp

end Q474.Arithmetic
