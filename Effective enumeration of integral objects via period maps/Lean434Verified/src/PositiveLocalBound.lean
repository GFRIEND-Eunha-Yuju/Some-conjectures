import IntClear
import ArrowPlace

open NumberField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem can_positive_local_bound :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], INPUT s : List (𝓞 K),
      ALL (_ : ∃ a ∈ s, a ≠ 0),
      FIND d : ℕ, 0 < d ∧ ∀ (p : Nat.Primes), d < p.val → ∀ ι : qbar →+* Qpbar p,
        ¬ ∀ a ∈ s, a ∈ (finPlace K ι).asIdeal) := by
  eff_intro K _ s hs
  eff_obtain d hd := can_int_clear_list K (s.map (fun a : 𝓞 K => (a : K)⁻¹))
  · eff
  eff_use d
  · eff
  refine ⟨hd.1, ?_⟩
  intro p hp ι hm
  obtain ⟨x, hx, hn⟩ := hs
  have hnx : (x : K) ≠ 0 := fun h => hn (RingOfIntegers.ext h)
  let y : 𝓞 K := ⟨(d : K) * (x : K)⁻¹,
    hd.2 ((x : K)⁻¹) (List.mem_map_of_mem (f := fun t : 𝓞 K => (t : K)⁻¹) hx)⟩
  have he : y * x = (d : 𝓞 K) := by
    apply RingOfIntegers.ext
    change (d : K) * (x : K)⁻¹ * (x : K) = algebraMap (𝓞 K) K (d : 𝓞 K)
    rw [mul_assoc, inv_mul_cancel₀ hnx, mul_one, map_natCast]
  have hmem : (d : 𝓞 K) ∈ (finPlace K ι).asIdeal := by
    rw [← he]
    exact (finPlace K ι).asIdeal.mul_mem_left y (hm x hx)
  rw [FinPlace.natCast_mem, resPrime_finPlace] at hmem
  exact hp.not_ge (Nat.le_of_dvd hd.1 hmem)

#print axioms can_positive_local_bound
end Q478.External
