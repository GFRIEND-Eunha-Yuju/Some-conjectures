import IntFixedCoordinates
import ExtraFormsStabilizer

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia IntermediateField Q478.Forms

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1900
set_option synthInstance.maxHeartbeats 350000

theorem can_int_sheets :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL [MulAction Gal(E/K) (Fin (m + 1))],
      (ALL g : Gal(E/K), getE (⇑g) ⟶ₑ getE (fun j : Fin (m + 1) => g • j)) ⟶ₑ
      ALL (x : List (sheetAlgebra K E (Fin (m + 1)))),
      getE (fun j => x.map (fun f => f.val j)) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (fixedField (MulAction.stabilizer Gal(E/K) j))))
          (_ : q.IsPrime), q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∀ z ∈ x.map (sheetEvaluation K E j), integralAt q z)) := by
  eff_intro K E _ _ _ _ hK hE hi s m _ ha x hx
  eff_apply can_int_fixed_coordinates K E hi s m
    (fun j => MulAction.stabilizer Gal(E/K) j) (fun j => x.map (sheetEvaluation K E j))
  · eff
  · eff
  · eff
  · eff
  · eff_intro j g hg
    eff_have ht : getE (fun i : Fin (m + 1) => g • i)
    · eff_apply ha g
      eff
    eff_change getE ((fun i : Fin (m + 1) => g • i) j = j)
    eff
  · simp only [List.map_map]
    eff_change getE (fun j => x.map (fun f => f.val j))
    eff

#print axioms can_int_sheets

end Q478.External
