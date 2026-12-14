import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring

namespace Q474.Arithmetic

variable {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (hf : Function.Injective f)
    (hden : ∀ x : S, ∃ (d : ℕ) (a : R), x * f t ^ d = f a)

include hf hden in
theorem clear_prime_dvd {p a : R} (hp : Prime p) (hnt : ¬ p ∣ t) :
    f p ∣ f a ↔ p ∣ a := by
  refine ⟨?_,fun h => map_dvd f h⟩
  rintro ⟨x,hx⟩
  obtain ⟨d,b,hb⟩ := hden x
  have h : a * t ^ d = p * b := by
    apply hf
    rw [map_mul, map_pow, hx, mul_assoc, hb, map_mul]
  exact (hp.dvd_or_dvd (show p ∣ a * t ^ d from ⟨b,h⟩)).resolve_right
    (fun he => hnt (hp.dvd_of_dvd_pow he))

include hf hden in
theorem clear_prime (ht : IsUnit (f t)) {p : R} (hp : Prime p) (hnt : ¬ p ∣ t) :
    Prime (f p) := by
  have hd := fun a => clear_prime_dvd f t hf hden (a := a) hp hnt
  have hdiv (x : S) (d : ℕ) (a : R) (he : x * f t ^ d = f a) :
      f p ∣ x ↔ p ∣ a := by
    rw [← hd, ← he]
    constructor
    · exact fun h => dvd_mul_of_dvd_left h _
    · intro h
      obtain ⟨u,hu⟩ := ht.pow d
      rw [← hu] at h
      have he := dvd_mul_of_dvd_left h (↑(u⁻¹) : S)
      simpa only [mul_assoc, Units.mul_inv, mul_one] using he
  refine ⟨(map_ne_zero_iff f hf).mpr hp.ne_zero, ?_, ?_⟩
  · intro hu
    exact hp.not_dvd_one ((hd 1).mp (by rw [map_one]; exact hu.dvd))
  intro x y h
  obtain ⟨d,a,ha⟩ := hden x
  obtain ⟨e,b,hb⟩ := hden y
  rw [hdiv x d a ha, hdiv y e b hb]
  apply hp.dvd_or_dvd
  apply (hd _).mp
  rw [map_mul, ← ha, ← hb, mul_mul_mul_comm]
  exact dvd_mul_of_dvd_left h _

end Q474.Arithmetic
