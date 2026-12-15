import OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Polynomial

namespace Q478.External

theorem hermite_lift (K L : IntermediateField ℚ ℂ) [NumberField K] [NumberField L]
    (incl : K ≤ L) (b d : ℕ) (hd : Module.finrank ℚ L ≤ d)
    (hb : (NumberField.discr K).natAbs ≤ b)
    (he : ∀ (p : Nat.Primes), b < p.val → ∀ ι : qbar →+* Qpbar p,
      (finPlace L ι).e = (finPlace K ι).e) :
    ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
      (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
      ∀ σ : GQ, σ x = x ↔ σ ∈ GK L := by
  apply Hermite.assemblyStep.bounded b d (GK L) (isOpen_GK L) ((index_GK L).le.trans hd)
  intro p hp ι g hg
  have nd : ¬ (p.val : ℤ) ∣ NumberField.discr K := by
    intro h
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Int.natAbs_dvd_natAbs.mpr h)
    exact (not_le_of_gt hp) (hle.trans hb)
  have hk := (not_dvd_discr_iff p.val K).mp nd ι hg
  exact (mem_localGal L ι).mp ((localInertia_le_localGal_iff ι incl).mpr
    (he p hp ι) ⟨hg, hk⟩)

#print axioms hermite_lift
end Q478.External

