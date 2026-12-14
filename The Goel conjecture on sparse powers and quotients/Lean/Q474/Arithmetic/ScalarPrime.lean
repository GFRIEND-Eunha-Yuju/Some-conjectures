import Q474.Arithmetic.MultiplierWitness

/-! In a unique-product group, the scalar prime divisibility criterion
follows by retaining just the terms whose coefficients survive modulo
the prime. This also removes any primitive-divisibility promise from
the prescribed-multiplier test. -/
namespace Q474.Arithmetic
open MonoidAlgebra
variable {Γ K : Type*} [CommGroup Γ] [UniqueProds Γ] [Field K]

theorem prime_scalar_dvd {p : Polynomial K} (hp : Prime p)
    (F G : MonoidAlgebra (Polynomial K) Γ) (h : single (1 : Γ) p ∣ F * G) :
    single (1 : Γ) p ∣ F ∨ single (1 : Γ) p ∣ G := by
  classical
  simp only [constant_dvd_iff] at h ⊢
  by_contra! hn
  have aux (L : MonoidAlgebra (Polynomial K) Γ) (hl : ∃ x, ¬ p ∣ L.coeff x) :
      (L.coeff.support.filter fun x => ¬ p ∣ L.coeff x).Nonempty := by
    obtain ⟨x,hx⟩ := hl
    exact ⟨x, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr
      (fun he => hx (by rw [he]; exact dvd_zero _)),hx⟩⟩
  obtain ⟨x,hx,y,hy,hu⟩ := UniqueProds.uniqueMul_of_nonempty (aux F hn.1) (aux G hn.2)
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  let s := (F.coeff.support ×ˢ G.coeff.support).filter fun t => t.1 * t.2 = x*y
  let f := fun t : Γ × Γ => F.coeff t.1 * G.coeff t.2
  have hm : (x,y) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have he : (F * G).coeff (x*y) = ∑ t ∈ s, f t := by
    unfold s f
    rw [Finset.sum_filter, Finset.sum_product]
    exact MonoidAlgebra.coeff_mul F G (x*y)
  have hd : p ∣ ∑ t ∈ s.erase (x,y), f t := by
    refine Finset.dvd_sum fun t ht => ?_
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨hs,hxy⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hs
    by_cases ha : p ∣ F.coeff t.1
    · exact dvd_mul_of_dvd_left ha _
    by_cases hb : p ∣ G.coeff t.2
    · exact dvd_mul_of_dvd_right hb _
    have h' := hu (Finset.mem_filter.mpr ⟨h1,ha⟩) (Finset.mem_filter.mpr ⟨h2,hb⟩) hxy
    exact (hne (Prod.ext h'.1 h'.2)).elim
  have hsum := h (x*y)
  rw [he, ← Finset.sum_erase_add _ _ hm] at hsum
  have hmul : p ∣ F.coeff x * G.coeff y := (dvd_add_right hd).mp hsum
  exact (hp.dvd_or_dvd hmul).elim hx' hy'

theorem cancel_primitive {D F : MonoidAlgebra (Polynomial K) Γ}
    (hD : ∀ c : Polynomial K, single (1 : Γ) c ∣ D → IsUnit c)
    (q : Polynomial K) (hq : q ≠ 0) (h : D ∣ single 1 q * F) : D ∣ F := by
  classical
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hq rfl).elim
  | h₂ q hu =>
    obtain ⟨q',he⟩ := isUnit_iff_exists_inv'.mp hu
    have hd := dvd_mul_of_dvd_right h (single (1 : Γ) q')
    rwa [← mul_assoc,single_mul_single,one_mul,he,show single (1 : Γ) (1 : Polynomial K) = 1 from rfl,
      one_mul] at hd
  | h₃ q p hq' hp ih =>
    apply ih hq'
    obtain ⟨L,hL⟩ := h
    have he : single (1 : Γ) p * (single 1 q * F) = D * L := by
      rw [← mul_assoc, single_mul_single, one_mul, hL]
    have hd : single (1 : Γ) p ∣ D * L := ⟨_,he.symm⟩
    obtain ⟨R,hR⟩ := (prime_scalar_dvd hp D L hd).resolve_left (fun hh => hp.not_isUnit (hD p hh))
    refine ⟨R, ?_⟩
    rw [hR, mul_left_comm D] at he
    exact mul_left_cancel₀ (fun hz => hp.ne_zero (single_eq_zero.mp hz)) he

theorem prescribed_without_promise [NormalizedGCDMonoid (Polynomial K)]
    (P Q : MonoidAlgebra (Polynomial K) Γ) (hQ : Q ≠ 0)
    (q : Polynomial K) (hq : q ≠ 0) (B : ℕ)
    (hB : max 1 (coefficientContent Q).natDegree ≤ B) :
    (∃ n : ℕ, 0 < n ∧ Q ∣ single (1 : Γ) (q ^ n) * P) ↔
      Q ∣ single (1 : Γ) (q ^ B) * P := by
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨D,hD,hp⟩ := primitive_part hQ
    have hne : D ≠ 0 := by
      intro he
      rw [he,mul_zero] at hD
      exact hQ hD
    have hd : D ∣ Q := by rw [hD]; exact dvd_mul_left _ _
    obtain ⟨J,hJ⟩ := cancel_primitive hp (q ^ n) (pow_ne_zero _ hq) (hd.trans h)
    have htest := (prescribed_identity_test P Q D J _ q (content_ne_zero hQ) hD hJ hne).mp
      ⟨n,hn,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hB
    rw [hk, pow_add, ← one_mul (1 : Γ), ← single_mul_single, mul_right_comm]
    exact dvd_mul_of_dvd_left htest _
  · exact fun h => ⟨_, lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hB),h⟩

end Q474.Arithmetic
