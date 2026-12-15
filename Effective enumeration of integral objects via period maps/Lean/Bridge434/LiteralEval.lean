import LiteralEff

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem guardedRecipe_eval (ps : List (List Poly)) {F : Type} [Field F]
    (β : F) (xs ys : List F) :
    ys ∈ (guardedRecipe ps).eval β xs ↔
      ∃ p ∈ ps, (∃ q ∈ p, q.eval β xs ≠ 0) ∧ ys = p.map (fun q => q.eval β xs) := by
  constructor
  · rintro ⟨c, hc, aux, hlen, _, hn, hy⟩
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    change aux.length = 0 at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    refine ⟨p, hp, ⟨q, hq, ?_⟩, ?_⟩
    · simpa using hn q (by simp)
    · simpa using hy
  · rintro ⟨p, hp, ⟨q, hq, hn⟩, hy⟩
    refine ⟨(0, [], [q], p), List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr
      ⟨q, hq, rfl⟩⟩, [], rfl, ?_, ?_, ?_⟩
    · simp
    · simpa using hn
    · simpa using hy

#print axioms guardedRecipe_eval

end Q478.External
