import Mathlib

/-! The last step of §6. A finite set of primes and bounds on the primary
exponents give a bound on the entire torsion group. -/

namespace Q473.Global

variable {A : Type*} [AddCommGroup A]

/-- A nonzero torsion element has a nonzero multiple killed by a prime.
Factor the least positive annihilator as a prime times a smaller integer. -/
theorem exists_prime_multiple {y : A} (hy : y ≠ 0)
    (ht : ∃ n : ℕ, 0 < n ∧ n • y = 0) :
    ∃ p q : ℕ, p.Prime ∧ q • y ≠ 0 ∧ p • (q • y) = 0 := by
  classical
  obtain ⟨hpos, hzero⟩ := Nat.find_spec ht
  have hne : Nat.find ht ≠ 1 := by
    intro he
    rw [he, one_smul] at hzero
    exact hy hzero
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd hne
  have hqpos : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    rw [hq, hz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hlt : q < Nat.find ht := by
    rw [hq]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hqpos
  refine ⟨p, q, hp, fun hz => Nat.find_min ht hlt ⟨hqpos, hz⟩, ?_⟩
  rw [← mul_smul, ← hq]
  exact hzero

/-- The product of the primary exponents annihilates every torsion element.
The multiple detecting a surviving prime is taken after multiplying by the
full product, so only a single prime factorization step is needed. -/
theorem product_annihilates (S : Finset ℕ) (e : ℕ → ℕ)
    (hsupport : ∀ p : ℕ, p.Prime → ∀ y : A, y ≠ 0 → p • y = 0 → p ∈ S)
    (hprimary : ∀ p ∈ S, ∀ (k : ℕ) (y : A), (p ^ k) • y = 0 → (p ^ e p) • y = 0)
    (x : A) (ht : ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    (∏ p ∈ S, p ^ e p) • x = 0 := by
  by_contra h
  obtain ⟨n, hn, hx⟩ := ht
  obtain ⟨p, q, hp, hnonzero, hkill⟩ :=
    exists_prime_multiple h ⟨n, hn, by rw [smul_comm, hx, smul_zero]⟩
  have hmem := hsupport p hp _ hnonzero hkill
  have hm := (Finset.mul_prod_erase S (fun t => t ^ e t) hmem).symm
  rw [hm, mul_smul, smul_comm q] at hnonzero hkill
  apply hnonzero
  apply hprimary p hmem (e p + 1)
  rw [pow_succ', mul_smul]
  exact hkill

/-- Applied to the torsion subgroup, this gives both finiteness and the
uniform bound in §6, including the case of an empty set of primes. -/
theorem torsion_card_bound (g : ℕ) (S : Finset ℕ) (e : ℕ → ℕ)
    (hprimes : ∀ p ∈ S, Nat.Prime p)
    (htorsion : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hsupport : ∀ p : ℕ, p.Prime → ∀ y : A, y ≠ 0 → p • y = 0 → p ∈ S)
    (hprimary : ∀ p ∈ S, ∀ (k : ℕ) (y : A), (p ^ k) • y = 0 → (p ^ e p) • y = 0)
    (hcard : ∀ n : ℕ, 0 < n →
      Finite {x : A // n • x = 0} ∧ Nat.card {x : A // n • x = 0} ≤ n ^ (2 * g)) :
    Finite A ∧ Nat.card A ≤ ∏ p ∈ S, p ^ (2 * g * e p) := by
  have hpos : 0 < ∏ p ∈ S, p ^ e p :=
    Finset.prod_pos fun p hp => pow_pos (hprimes p hp).pos _
  obtain ⟨hfin, hle⟩ := hcard _ hpos
  let f : A → {x : A // (∏ p ∈ S, p ^ e p) • x = 0} :=
    fun x => ⟨x, product_annihilates S e hsupport hprimary x (htorsion x)⟩
  have hinj : Function.Injective f := fun _ _ h => congrArg Subtype.val h
  letI := hfin
  refine ⟨Finite.of_injective f hinj, (Nat.card_le_card_of_injective f hinj).trans ?_⟩
  apply hle.trans
  rw [← Finset.prod_pow]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.mul_comm (e p)]

end Q473.Global
