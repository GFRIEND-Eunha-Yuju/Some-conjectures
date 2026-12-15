import HermiteCommon

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective Polynomial

namespace Q478.External
noncomputable section
open scoped Classical

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1000

@[effect] theorem candidate_eff : Eff candidate := by
  unfold candidate
  eff

@[effect] theorem hermite_eff : Eff hermiteBound := by
  unfold hermiteBound
  eff

@[effect] theorem roots_eff [EnumQbar] : Eff liftRoots := by
  unfold liftRoots
  eff

theorem common_eff [EnumQbar] : Can (INPUT b : ℕ, INPUT d : ℕ, nfData (commonField b d)) := by
  eff_intro b d
  eff_have hs : getE (liftRoots b d)
  · eff
  eff_obtain l hl := hs
  beta_reduce at hl
  have he : commonField b d = genField l := by
    unfold commonField
    apply eq_of_forall_ge_iff
    intro K
    have hx (x : qbar) : x ∈ l ↔ x ∈ liftRoots b d := by
      rw [← Multiset.mem_coe, hl, Finset.mem_val]
    simp only [genField_le, Finset.mem_toList, hx]
  rw [he]
  eff

#print axioms common_eff
end
end Q478.External

