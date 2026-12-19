import IntGenerators

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1600

theorem can_int_all_marked :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d), INPUT s : List (𝓞 K),
      ALL good : FinPlace K → Prop,
      (ALL (v : FinPlace K) (_ : (d : 𝓞 K) ∈ v.asIdeal)
        (_ : ¬ ∀ a ∈ s, a ∈ v.asIdeal),
        INPUT l : List (𝓞 K), ALL (_ : Ideal.span {z | z ∈ l} = v.asIdeal),
        getE (good v)) ⟶ₑ
      getE (∀ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal →
        (¬ ∀ a ∈ s, a ∈ v.asIdeal) → good v)) := by
  classical
  eff_intro K _ h d hd s good hg
  eff_via ¬ ∃ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal ∧
    ((¬ ∀ a ∈ s, a ∈ v.asIdeal) ∧ ¬ good v)
  · eff_have ht : getE (∃ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal ∧
        ((¬ ∀ a ∈ s, a ∈ v.asIdeal) ∧ ¬ good v))
    · eff_apply can_int_exists_place K d hd (fun v =>
        ((¬ ∀ a ∈ s, a ∈ v.asIdeal) ∧ ¬ good v))
      · eff
      · eff
      · eff_intro v hv hm
        eff_cases hs : ∀ a ∈ s, a ∈ v.asIdeal
        · eff
        · eff_false
          exact fun h' => h'.1 hs
        · eff_obtain l hl := can_int_generators K d hd v.asIdeal hv
          · eff
          · eff
          · eff
          eff_have hu : getE (good v)
          · eff_apply hg v hv hs l hl <;> eff
          eff
    eff
  · apply propext
    simp only [not_exists, not_and, not_not]

#print axioms can_int_all_marked

end Q478.External

