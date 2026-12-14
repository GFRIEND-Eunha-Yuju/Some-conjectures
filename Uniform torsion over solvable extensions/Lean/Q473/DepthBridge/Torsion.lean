import Mathlib

namespace Q473.DepthBridge

variable {T : Type*} [AddCommGroup T]

/-- An exponent bound for points of positive exact prime-power order
annihilates the whole primary part satisfying the same predicate. -/
theorem primary_nsmul_eq_zero_of_exact_bound {p B k : ℕ} (hp : p.Prime)
    (P : T → Prop)
    (hbound : ∀ n : ℕ, 0 < n → ∀ x : T, P x → addOrderOf x = p ^ n → n ≤ B)
    (x : T) (hx : P x) (hk : (p ^ k) • x = 0) :
    (p ^ B) • x = 0 := by
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hk)
  have hle : n ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Nat.zero_le B
    · exact hbound n hpos x hx hn
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hn]
  exact pow_dvd_pow p hle

variable {G N : Type*} [Group G] [SMul G T]

/-- An additive embedding of the torsion layer preserves the ambient order.
Equivariance is stated on pairs in the layer, so no new action on its subtype
is needed. The subgroup D can be any term of a derived series. -/
theorem exact_order_and_fixed_of_embedding {p n : ℕ}
    (D : Subgroup G) (U : AddSubgroup T) (e : U →+ (N → ZMod (p ^ n)))
    (he : Function.Injective e)
    (F : G → (N → ZMod (p ^ n)) → (N → ZMod (p ^ n)))
    (hrep : ∀ g : G, ∀ x y : U, g • (x : T) = (y : T) → F g (e x) = e y)
    (x : U) (horder : addOrderOf (x : T) = p ^ n)
    (hfix : ∀ g ∈ D, g • (x : T) = (x : T)) :
    addOrderOf (e x) = p ^ n ∧ ∀ g ∈ D, F g (e x) = e x := by
  refine ⟨?_, fun g hg => hrep g x x (hfix g hg)⟩
  calc
    addOrderOf (e x) = addOrderOf x := addOrderOf_injective e he x
    _ = addOrderOf (x : T) := (addOrderOf_injective U.subtype
      (fun _ _ h => Subtype.ext h) x).symm
    _ = p ^ n := horder

/-- A uniform bound for fixed vectors at the finite levels annihilates every
fixed primary torsion point. Only the positive layers need be represented. -/
theorem primary_nsmul_eq_zero_of_fixed_level_bound {p B k : ℕ} (hp : p.Prime)
    (D : Subgroup G) (U : ℕ → AddSubgroup T)
    (hU : ∀ n : ℕ, 0 < n → ∀ x : T, (p ^ n) • x = 0 → x ∈ U n)
    (e : ∀ n : ℕ, 0 < n → (U n →+ (N → ZMod (p ^ n))))
    (he : ∀ n hn, Function.Injective (e n hn))
    (F : ∀ n : ℕ, G → (N → ZMod (p ^ n)) → (N → ZMod (p ^ n)))
    (hrep : ∀ n hn (g : G) (x y : U n), g • (x : T) = (y : T) →
      F n g (e n hn x) = e n hn y)
    (hbound : ∀ n : ℕ, 0 < n → ∀ v : N → ZMod (p ^ n), addOrderOf v = p ^ n →
      (∀ g ∈ D, F n g v = v) → n ≤ B)
    (x : T) (hfix : ∀ g ∈ D, g • x = x) (hk : (p ^ k) • x = 0) :
    (p ^ B) • x = 0 := by
  refine primary_nsmul_eq_zero_of_exact_bound hp (fun y => ∀ g ∈ D, g • y = y)
    ?_ x hfix hk
  intro n hn y hy ho
  have hkill : (p ^ n) • y = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [ho]
  let z : U n := ⟨y, hU n hn y hkill⟩
  obtain ⟨horder, hfixed⟩ := exact_order_and_fixed_of_embedding
    (p := p) (n := n) D (U n) (e n hn) (he n hn) (F n) (hrep n hn) z ho hy
  exact hbound n hn (e n hn z) horder hfixed

end Q473.DepthBridge
