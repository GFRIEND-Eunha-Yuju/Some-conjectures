import HermiteNormal
import HermiteLift

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Polynomial

namespace Q478.External

theorem common_fixes_open (b d : ℕ) (H : Subgroup GQ) (ho : IsOpen (H : Set GQ))
    (hi : H.index ≤ d) (hu : ∀ (p : Nat.Primes), b < p.val →
      ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ H) :
    GK (commonField b d) ≤ H := by
  obtain ⟨f, x, hf, hdeg, hc, hx, hs⟩ := Hermite.assemblyStep.bounded b d H ho hi hu
  obtain ⟨a, ha⟩ := candidate_exists _ _ f hdeg hc
  have hmem : x ∈ liftRoots b d := by
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [ha, Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨hf.ne_zero, hx⟩
  exact fun σ hσ => (hs σ).mp ((fix_roots b d σ).mp hσ x hmem)

theorem common_fixes_relative (K : IntermediateField ℚ ℂ) [NumberField K]
    (b d : ℕ) (hb : (NumberField.discr K).natAbs ≤ b)
    (H : Subgroup (GK K)) (ho : IsOpen (H : Set (GK K))) (hi : H.index ≤ d)
    (hu : ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p → resK K ι g ∈ H) :
    GK (commonField b (d * Module.finrank ℚ K)) ≤ H.map (GK K).subtype := by
  apply common_fixes_open
  · exact (isOpen_GK K).isOpenMap_subtype_val _ ho
  · rw [Subgroup.index_map_subtype, index_GK]
    exact Nat.mul_le_mul_right _ hi
  · intro p hp ι g hg
    have nd : ¬ (p.val : ℤ) ∣ NumberField.discr K := by
      intro h
      exact (not_le_of_gt hp) ((Nat.le_of_dvd (Int.natAbs_pos.mpr
        (NumberField.discr_ne_zero K)) (Int.natAbs_dvd_natAbs.mpr h)).trans hb)
    exact ⟨_, hu p hp ι ⟨g, (not_dvd_discr_iff p.val K).mp nd ι hg⟩ hg, rfl⟩

#print axioms common_fixes_relative
end Q478.External
