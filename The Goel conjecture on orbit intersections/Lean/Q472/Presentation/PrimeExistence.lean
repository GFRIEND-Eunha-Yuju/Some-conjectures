import Q472.Presentation.GoodPrime

/-!
Existence of an independence certificate only needs the ascending chain
condition on the ambient group. The chain of inverse images of the column
span under multiplication by n! stabilises. Large primes then give no new
points in that span by division. No ambient basis is required.
-/

namespace Q472.Presentation.PrimeExistence

variable {G : Type*} [AddCommGroup G] {r : ℕ}

def preimage (f : (Fin r → ℤ) →+ G) (n : ℕ) : Submodule ℤ G where
  carrier := {b | ∃ x, (n.factorial : ℤ) • b = f x}
  zero_mem' := ⟨0, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [smul_add, hx, hy, map_add]⟩
  smul_mem' := by
    rintro z b ⟨x, hx⟩
    exact ⟨z • x, by rw [smul_comm, hx, map_zsmul]⟩

theorem preimage_mono (f : (Fin r → ℤ) →+ G) : Monotone (preimage f) := by
  apply monotone_nat_of_le_succ
  rintro n b ⟨x, hx⟩
  refine ⟨((n + 1 : ℕ) : ℤ) • x, ?_⟩
  rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, hx, map_zsmul]

theorem closed_prime [IsNoetherian ℤ G] (f : (Fin r → ℤ) →+ G) :
    ∃ p : ℕ, p.Prime ∧
      ∀ b : G, (∃ x, (p : ℤ) • b = f x) → ∃ z, b = f z := by
  let chain : ℕ →o Submodule ℤ G := ⟨preimage f, preimage_mono f⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ G) chain
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (n.factorial + n + 1)
  have hlt : n.factorial < p := by omega
  have hcop : Nat.Coprime p n.factorial :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos n) hlt)
  have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA p n.factorial +
      (n.factorial : ℤ) * Int.gcdB p n.factorial := by
    have hg : Int.gcd (p : ℤ) (n.factorial : ℤ) = 1 := hcop
    rw [← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]
  refine ⟨p, hp, ?_⟩
  rintro b ⟨x, hx⟩
  have hm : b ∈ preimage f p := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hp.pos (le_refl p)
    refine ⟨(k : ℤ) • x, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm, mul_smul, hx, map_zsmul]
  have hstable : preimage f n = preimage f p := hn p (by omega)
  rw [← hstable] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨Int.gcdA p n.factorial • x + Int.gcdB p n.factorial • y, ?_⟩
  calc
    b = (1 : ℤ) • b := (one_smul ℤ b).symm
    _ = f (Int.gcdA p n.factorial • x + Int.gcdB p n.factorial • y) := by
      rw [hbez, add_smul, mul_comm (p : ℤ), mul_comm (n.factorial : ℤ),
        mul_smul, mul_smul, hx, hy, map_add, map_zsmul, map_zsmul]

theorem exists_good_prime [IsNoetherian ℤ G] (f : (Fin r → ℤ) →+ G)
    (hf : Function.Injective f) :
    ∃ p : ℕ, p.Prime ∧ (∀ b : G, (p : ℤ) • b = 0 → b = 0) ∧
      (∀ a : Fin r → Fin p,
        (∃ b : G, (p : ℤ) • b = f (fun i => ((a i).val : ℤ))) →
        ∀ i, (a i).val = 0) := by
  obtain ⟨p, hp, hc⟩ := closed_prime f
  exact ⟨p, hp, GoodPrime.good_of_closed f hf hp hc⟩

end Q472.Presentation.PrimeExistence
