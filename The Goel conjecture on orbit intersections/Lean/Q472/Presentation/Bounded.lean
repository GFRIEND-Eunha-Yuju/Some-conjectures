import Q472.Presentation.PrimeExistence

/-!
The common condition for the Mordell–Weil and multiplicative applications:
every finitely generated subgroup has a saturation of bounded exponent
modulo that subgroup. The exponent itself is only used in the termination
proof, never evaluated in the certificate search.
-/

namespace Q472.Presentation.PrimeExistence

def BoundedDivision (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (r : ℕ) (g : (Fin r → ℤ) →+ G), ∃ e : ℕ, 0 < e ∧
    ∀ x : G, (∃ n : ℕ, 0 < n ∧ ∃ z, n • x = g z) → ∃ y, e • x = g y

variable {G : Type*} [AddCommGroup G]

theorem of_noetherian [IsNoetherian ℤ G] : BoundedDivision G := by
  intro r f
  let chain : ℕ →o Submodule ℤ G := ⟨preimage f, preimage_mono f⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ G) chain
  refine ⟨n.factorial, Nat.factorial_pos n, ?_⟩
  rintro b ⟨m, hm, x, hx⟩
  have hmem : b ∈ preimage f (n + m) := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm (Nat.le_add_left m n)
    refine ⟨k • x, ?_⟩
    rw [natCast_zsmul, hk, mul_comm, mul_smul, hx, map_nsmul]
  have hstable : preimage f n = preimage f (n + m) := hn (n + m) (by omega)
  rw [← hstable] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, by simpa only [natCast_zsmul] using hy⟩

theorem exists_good_of_bounded (h : BoundedDivision G) {r : ℕ}
    (f : (Fin r → ℤ) →+ G) (hf : Function.Injective f) :
    ∃ p : ℕ, p.Prime ∧ (∀ b : G, (p : ℤ) • b = 0 → b = 0) ∧
      (∀ a : Fin r → Fin p,
        (∃ b : G, (p : ℤ) • b = f (fun i => ((a i).val : ℤ))) →
        ∀ i, (a i).val = 0) := by
  obtain ⟨e, he, hdiv⟩ := h r f
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (e + 1)
  have hcop : Nat.Coprime p e :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he hlarge)
  have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA p e +
      (e : ℤ) * Int.gcdB p e := by
    have hg : Int.gcd (p : ℤ) (e : ℤ) = 1 := hcop
    rw [← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]
  refine ⟨p, hp, GoodPrime.good_of_closed f hf hp ?_⟩
  rintro b ⟨x, hx⟩
  obtain ⟨y, hy⟩ := hdiv b ⟨p, hp.pos, x, by simpa only [natCast_zsmul] using hx⟩
  refine ⟨Int.gcdA p e • x + Int.gcdB p e • y, ?_⟩
  calc
    b = (1 : ℤ) • b := (one_smul ℤ b).symm
    _ = f (Int.gcdA p e • x + Int.gcdB p e • y) := by
      rw [hbez, add_smul, mul_comm (p : ℤ), mul_comm (e : ℤ), mul_smul, mul_smul,
        hx, natCast_zsmul, hy, map_add, map_zsmul, map_zsmul]

end Q472.Presentation.PrimeExistence
