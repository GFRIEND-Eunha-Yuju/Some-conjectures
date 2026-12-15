import Mathlib

namespace Q478

theorem etale_unit {D S : Type*} [CommRing D] [IsLocalRing D] [CommRing S] [Algebra D S]
    (P Q : Ideal S) [P.LiesOver (IsLocalRing.maximalIdeal D)] (h : Q ≤ P)
    {r : S} (hr : r ∉ P) {d : D}
    (hd : algebraMap D (S ⧸ Q) d = Ideal.Quotient.mk Q r) : IsUnit d := by
  by_contra hn
  have hm : d ∈ IsLocalRing.maximalIdeal D := hn
  rw [P.over_def (IsLocalRing.maximalIdeal D)] at hm
  change algebraMap D S d ∈ P at hm
  change Ideal.Quotient.mk Q (algebraMap D S d) = Ideal.Quotient.mk Q r at hd
  have hs : r - algebraMap D S d ∈ P := h (Ideal.Quotient.eq.mp hd.symm)
  exact hr (by simpa only [sub_add_cancel] using P.add_mem hs hm)

#print axioms etale_unit
end Q478
