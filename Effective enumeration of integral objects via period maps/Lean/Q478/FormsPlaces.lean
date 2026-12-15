import Mathlib.Data.List.Basic

namespace Q478.Forms

/-- Input from factorization of the atlas algebra and the local arithmetic
of each field. Supports may overestimate the bad primes. -/
structure PlaceData (V F : Type) (W : F → Type) (G : Type) where
  factors : List F
  factors_complete : ∀ f, f ∈ factors
  generators : List G
  generators_complete : ∀ g, g ∈ generators
  below : ∀ f, W f → V
  above : ∀ f, V → List (W f)
  above_iff : ∀ f v w, w ∈ above f v ↔ below f w = v
  lying_over : ∀ f v, ∃ w, below f w = v
  discriminant : F → List V
  denominators : ∀ f, G → List (W f)
  unramified : ∀ f, W f → Bool
  integral : ∀ f, W f → G → Bool
  ramification_support : ∀ f w, below f w ∉ discriminant f → unramified f w = true
  denominator_support : ∀ f w g, w ∉ denominators f g → integral f w g = true

namespace PlaceData

variable {V F G : Type} {W : F → Type} (D : PlaceData V F W G)

def marked (chosen : F) : List V :=
  D.discriminant chosen ++
    D.generators.flatMap fun g => (D.denominators chosen g).map (D.below chosen)

def works (v : V) : Prop :=
  ∃ f, ∃ w : W f, D.below f w = v ∧ D.unramified f w = true ∧
    ∀ g, D.integral f w g = true

def localCriterion (S : List V) : Prop :=
  ∀ v, v ∉ S → D.works v

def checkPlace (v : V) : Bool :=
  D.factors.any fun f => (D.above f v).any fun w =>
    D.unramified f w && D.generators.all (D.integral f w)

theorem checkPlace_iff (v : V) : D.checkPlace v = true ↔ D.works v := by
  simp [checkPlace, works, List.any_eq_true, List.all_eq_true, D.factors_complete,
    D.generators_complete, D.above_iff]

theorem works_of_unmarked (chosen : F) (v : V) (hv : v ∉ D.marked chosen) :
    D.works v := by
  obtain ⟨w, hw⟩ := D.lying_over chosen v
  refine ⟨chosen, w, hw, D.ramification_support chosen w ?_, ?_⟩
  · intro h
    apply hv
    rw [← hw]
    exact List.mem_append.mpr (.inl h)
  · intro g
    apply D.denominator_support chosen w g
    intro h
    apply hv
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨g, D.generators_complete g, List.mem_map.mpr ⟨w, h, hw⟩⟩))

variable [DecidableEq V]

def test (S : List V) (chosen : F) : Bool :=
  (D.marked chosen).all fun v => if v ∈ S then true else D.checkPlace v

theorem test_iff (S : List V) (chosen : F) :
    D.test S chosen = true ↔ D.localCriterion S := by
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    by_cases hm : v ∈ D.marked chosen
    · have hx := h v hm
      rw [if_neg hv] at hx
      exact (D.checkPlace_iff v).mp hx
    · exact D.works_of_unmarked chosen v hm
  · intro h v _
    by_cases hv : v ∈ S
    · rw [if_pos hv]
    · rw [if_neg hv]
      exact (D.checkPlace_iff v).mpr (h v hv)

end PlaceData
end Q478.Forms
