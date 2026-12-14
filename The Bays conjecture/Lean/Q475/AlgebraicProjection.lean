import Mathlib

namespace Q475
open Module
theorem algebraic_projection (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (W : Submodule K ℂ) [FiniteDimensional K W] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (g : ℂ →ₗ[K] L), ∀ x ∈ W, g x = 0 → x = 0 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (finrank ℚ K * finrank K W + 1)
  letI : NeZero p := ⟨hprime.ne_zero⟩
  let L := CyclotomicField p K
  have hz := IsCyclotomicExtension.zeta_spec p K L
  have hh := IsPrimitiveRoot.lcm_totient_le_finrank hz hz
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hprime.pos hprime.pos))
  rw [Nat.lcm_self,Nat.totient_prime hprime,← finrank_mul_finrank ℚ K L] at hh
  have hle : finrank K W ≤ finrank K L :=
    Nat.le_of_mul_le_mul_left (by omega : finrank ℚ K * finrank K W ≤ finrank ℚ K * finrank K L)
      (finrank_pos (R := ℚ) (M := K))
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hle
  let f := (finBasis K W).constr K v
  have hi : Function.Injective f :=
    (finBasis K W).injective_constr_of_linearIndependent (R₂ := K) hv
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f
  refine ⟨L,inferInstance,inferInstance,inferInstance,g,?_⟩
  intro x hx he
  have h : f (⟨x,hx⟩ : W) = f 0 := by
    rw [map_zero,← hg]
    exact he
  exact congrArg Subtype.val (hi h)
end Q475

