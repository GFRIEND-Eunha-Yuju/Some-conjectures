import Q478.FormsPlaces
import Mathlib

namespace Q478.Forms

abbrev PlaceCode := List (List (Bool × List Bool))

def runPlaceCode (c : PlaceCode) : Bool :=
  c.all fun row => row.any fun entry => entry.1 && entry.2.all (fun b => b)

namespace PlaceData

variable {V F G : Type} {W : F → Type} (D : PlaceData V F W G) [DecidableEq V]

def encode (S : List V) (chosen : F) : PlaceCode :=
  ((D.marked chosen).filter fun v => decide (v ∉ S)).map fun v =>
    D.factors.flatMap fun f => (D.above f v).map fun w =>
      (D.unramified f w, D.generators.map (D.integral f w))

theorem test_eq_runPlaceCode (S : List V) (chosen : F) :
    D.test S chosen = runPlaceCode (D.encode S chosen) := by
  have eq_of_true : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by
    intro a b
    cases a <;> cases b <;> simp
  have band {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
    cases a <;> cases b <;> simp
  apply eq_of_true
  rw [D.test_iff]
  unfold runPlaceCode encode
  rw [List.all_eq_true]
  constructor
  · intro h row hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f, w, hw, hu, hi⟩ := h v (of_decide_eq_true (List.mem_filter.mp hv).2)
    apply List.any_eq_true.mpr
    refine ⟨(D.unramified f w, D.generators.map (D.integral f w)), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨f, D.factors_complete f,
        List.mem_map.mpr ⟨w, (D.above_iff f v w).mpr hw, rfl⟩⟩
    · apply band.mpr
      refine ⟨hu, List.all_eq_true.mpr ?_⟩
      intro b hb
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hb
      exact hi g
  · intro h v hv
    by_cases hm : v ∈ D.marked chosen
    · have hr := h _ (List.mem_map.mpr ⟨v,
        List.mem_filter.mpr ⟨hm, decide_eq_true hv⟩, rfl⟩)
      obtain ⟨e, he, ht⟩ := List.any_eq_true.mp hr
      obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      obtain ⟨hu, hi⟩ := band.mp ht
      refine ⟨f, w, (D.above_iff f v w).mp hw, hu, ?_⟩
      intro g
      exact List.all_eq_true.mp hi _ (List.mem_map.mpr ⟨g, D.generators_complete g, rfl⟩)
    · exact D.works_of_unmarked chosen v hm

end PlaceData
end Q478.Forms
