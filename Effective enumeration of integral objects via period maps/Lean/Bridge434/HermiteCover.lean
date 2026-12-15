import HermiteLift
import Mathlib

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Polynomial

namespace Q478.External
noncomputable section
open scoped Classical

def candidate (B d : ℕ) (a : Fin (d+1) → Fin (2*B+1)) : Polynomial ℤ :=
  ∑ i : Fin (d+1), C ((a i).val - (B : ℤ)) * X ^ i.val

theorem candidate_exists (B d : ℕ) (f : Polynomial ℤ) (hd : f.natDegree ≤ d)
    (hb : ∀ i, (f.coeff i).natAbs ≤ B) :
    ∃ a, candidate B d a = f := by
  let a : Fin (d+1) → Fin (2*B+1) := fun i =>
    ⟨(f.coeff i.val + B).toNat, by have := hb i.val; omega⟩
  have h (i : Fin (d+1)) : ((a i).val : ℤ) - B = f.coeff i.val := by
    have := hb i.val
    dsimp [a]
    omega
  refine ⟨a, ?_⟩
  unfold candidate
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  exact (f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)).symm

def liftRoots (b d : ℕ) : Finset qbar :=
  Finset.univ.biUnion fun a => ((candidate (hermiteBound b d) d a).aroots qbar).toFinset

theorem lift_le (K L M : IntermediateField ℚ ℂ) [NumberField K] [NumberField L]
    (incl : K ≤ L) (b d : ℕ) (hd : Module.finrank ℚ L ≤ d)
    (hb : (NumberField.discr K).natAbs ≤ b)
    (he : ∀ (p : Nat.Primes), b < p.val → ∀ ι : qbar →+* Qpbar p,
      (finPlace L ι).e = (finPlace K ι).e)
    (hm : ∀ x ∈ liftRoots b d, (x : ℂ) ∈ M) : L ≤ M := by
  obtain ⟨f, x, hf, hdeg, hc, hx, hs⟩ := hermite_lift K L incl b d hd hb he
  obtain ⟨a, ha⟩ := candidate_exists _ _ f hdeg hc
  have hmem : x ∈ liftRoots b d := by
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [ha, Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨hf.ne_zero, hx⟩
  exact (GK_le_iff M L).mp (fun σ hσ => (hs σ).mp ((mem_GK M).mp hσ x (hm x hmem)))

#print axioms lift_le
end
end Q478.External

