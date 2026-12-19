import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open Polynomial

namespace Q478

theorem etale_integral_image {D K A : Type*} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K]
    [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra D A]
    {x : A} (hx : IsIntegral D x) : ∃ d : D, algebraMap D A d = x := by
  obtain ⟨p, hp, hx⟩ := hx
  have hs : p.Splits := by
    refine Splits.of_splits_map_of_injective (IsFractionRing.injective D K)
      (IsAlgClosed.splits _) ?_
    intro a ha
    refine (isIntegrallyClosed_iff K (R := D)).mp inferInstance ⟨p, hp, ?_⟩
    change aeval a p = 0
    rw [← eval_map_algebraMap]
    exact (mem_roots (hp.map (algebraMap D K)).ne_zero).mp ha
  have hmem : x ∈ (p.map (algebraMap D A)).roots := by
    rw [mem_roots (hp.map (algebraMap D A)).ne_zero, IsRoot.def, eval_map_algebraMap]
    exact hx
  rw [hs.roots_map_of_ne_zero (hp.map (algebraMap D A)).ne_zero] at hmem
  obtain ⟨d, _, hd⟩ := Multiset.mem_map.mp hmem
  exact ⟨d, hd⟩

end Q478
