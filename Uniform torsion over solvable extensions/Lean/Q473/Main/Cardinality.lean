import Q473.Main.Family
namespace Q473.Main
open Q473.Fields Q473.Variety
variable {g d : ℕ}

theorem uniform_torsion_card {B : ℕ} (hb : Supported g d B)
    (h : ℕ) (he : ∀ p : ℕ, Nat.Prime p → ∃ e, Primary g d p h e)
    (hc : ∀ i : Member g d, ∀ n : ℕ, 0 < n →
      Finite ↥(division i.variety.Points n) ∧
      Nat.card ↥(division i.variety.Points n) ≤ n ^ (2 * g)) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      Finite ↥(torsionOver A (solvableLayer K h)) ∧
      Nat.card ↥(torsionOver A (solvableLayer K h)) ≤ C := by
  classical
  let S := (Finset.range (B+1)).filter Nat.Prime
  have ex : ∀ p, ∃ e, p ∈ S → Primary g d p h e := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨e, hbound⟩ := he p (Finset.mem_filter.mp hp).2
      exact ⟨e, fun _ => hbound⟩
    · exact ⟨0, fun ht => (hp ht).elim⟩
  choose e bound using ex
  refine ⟨∏ p ∈ S, p ^ (2*g*e p), ?_⟩
  intro K _ _ A hg hd hcm
  let i : Member g d := {K := K, variety := A, dimension := hg, degree := hd, nonCM := hcm}
  refine fixedTorsion_cardinality (action A) (solvableLayer K h).fixingSubgroup g h
    (derivedSeries_le_layer_fixingSubgroup K h) S e
    (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_ (hc i)
  · intro p hp x hx hk hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hb i p hp x hx hk h hf)), hp⟩
  · intro p hp k x hk hf
    exact bound p hp i k x hf hk

end Q473.Main

