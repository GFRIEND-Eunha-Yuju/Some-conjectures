import HermiteCommon

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

theorem finPlace_e_eq_one_of_discr_lt (E : IntermediateField ℚ ℂ) [NumberField E]
    (p : Nat.Primes) (hp : (NumberField.discr E).natAbs < p.val)
    (ι : qbar →+* Qpbar p) : (finPlace E ι).e = 1 := by
  have nd : ¬ (p.val : ℤ) ∣ NumberField.discr E := by
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) (Int.natAbs_dvd_natAbs.mpr h))
  exact (inertia_le_localGal_iff E ι).mp ((not_dvd_discr_iff p.val E).mp nd ι)

#print axioms finPlace_e_eq_one_of_discr_lt

end Q478.External
