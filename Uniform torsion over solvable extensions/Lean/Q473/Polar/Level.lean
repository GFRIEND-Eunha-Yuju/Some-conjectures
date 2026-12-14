import Mathlib

namespace Q473.Polar

/-- The auxiliary primes do not divide the fixed level. -/
theorem polar_prime_coprime_level {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1)
    (u : ℕ) : Nat.Coprime p (3 ^ u) := by
  have hne : p ≠ 3 := by omega
  exact ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hne).pow_right u

/-- The integral multiples of a rational map and its inverse have both
compositions equal to multiplication by the denominator squared.
One Bézout coefficient removes the denominator on the entire level group. -/
theorem polar_level_inverses {p u : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1)
    {G : Type*} [AddGroup G] (hN : ∀ x : G, (3 : ℤ) ^ u • x = 0)
    (U V : G →+ G) (hVU : ∀ x, V (U x) = (p : ℤ) ^ 2 • x)
    (hUV : ∀ x, U (V x) = (p : ℤ) ^ 2 • x) :
    ∃ r s : ℤ, r * p + s * 3 ^ u = 1 ∧
      (∀ x, r • V (r • U x) = x) ∧ (∀ x, r • U (r • V x) = x) := by
  have hcop : IsCoprime (p : ℤ) ((3 : ℤ) ^ u) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (polar_prime_coprime_level hp h4 u).isCoprime
  obtain ⟨r, s, hrs⟩ := hcop
  have hcancel (x : G) : r • ((p : ℤ) • x) = x := by
    have hx := congrArg (fun n : ℤ => n • x) hrs
    simpa only [add_zsmul, mul_zsmul, hN, zsmul_zero, add_zero, one_zsmul] using hx
  have hsquare (x : G) : r • (r • ((p : ℤ) ^ 2 • x)) = x := by
    rw [pow_two, mul_zsmul, hcancel, hcancel]
  refine ⟨r, s, hrs, ?_, ?_⟩
  · intro x
    rw [map_zsmul, hVU, hsquare]
  · intro x
    rw [map_zsmul, hUV, hsquare]

/-- On the commutative torsion group, the two actions give an additive
automorphism with the specified forward and inverse formulas. -/
theorem exists_polar_level_equiv {p u : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1)
    {G : Type*} [AddCommGroup G] (hN : ∀ x : G, (3 : ℤ) ^ u • x = 0)
    (U V : G →+ G) (hVU : ∀ x, V (U x) = (p : ℤ) ^ 2 • x)
    (hUV : ∀ x, U (V x) = (p : ℤ) ^ 2 • x) :
    ∃ (r s : ℤ) (T : G ≃+ G), r * p + s * 3 ^ u = 1 ∧
      (∀ x, T x = r • U x) ∧ (∀ x, T.symm x = r • V x) := by
  obtain ⟨r, s, hrs, hleft, hright⟩ := polar_level_inverses hp h4 hN U V hVU hUV
  let T : G ≃+ G :=
    { toFun := fun x => r • U x
      invFun := fun x => r • V x
      left_inv := hleft
      right_inv := hright
      map_add' := fun x y => by rw [map_add, smul_add] }
  exact ⟨r, s, T, hrs, fun _ => rfl, fun _ => rfl⟩

/-- This form accepts the natural scalar actions of the two block numerators. -/
theorem exists_polar_level_equiv_nat {p u : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1)
    {G : Type*} [AddCommGroup G] (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0)
    (U V : G →+ G) (hVU : ∀ x, V (U x) = p ^ 2 • x)
    (hUV : ∀ x, U (V x) = p ^ 2 • x) :
    ∃ (r s : ℤ) (T : G ≃+ G), r * p + s * 3 ^ u = 1 ∧
      (∀ x, T x = r • U x) ∧ (∀ x, T.symm x = r • V x) := by
  refine exists_polar_level_equiv (u := u) hp h4 ?_ U V ?_ ?_
  · intro x
    have ha : (((3 : ℕ) ^ u : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul, hN]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ha
  · intro x
    rw [← Nat.cast_pow, natCast_zsmul, hVU]
  · intro x
    rw [← Nat.cast_pow, natCast_zsmul, hUV]

/-- Transport a marked basis under a pulled-back pairing. -/
theorem polar_marking_pairing {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Type*} (T : G ≃+ G) (α : H ≃+ G) (old new : G → G → A)
    (hpull : ∀ x y, new x y = old (T x) (T y)) (x y : H) :
    new ((α.trans T.symm) x) ((α.trans T.symm) y) = old (α x) (α y) := by
  rw [hpull]
  simp

end Q473.Polar
