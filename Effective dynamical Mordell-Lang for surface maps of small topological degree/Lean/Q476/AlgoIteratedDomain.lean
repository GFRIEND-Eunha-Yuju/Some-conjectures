import Mathlib
import Q476.AlgoOrbit

namespace Q476.Algo

variable {X : Type*}

/-- A point may be iterated once more exactly when the first step is
legal on the surface and its image admits all remaining steps. -/
def iteratedDomain (S D : Set X) (f : X → X) : ℕ → Set X
  | 0 => S
  | n + 1 => (S ∩ D) ∩ f ⁻¹' iteratedDomain S D f n

theorem iteratedDomain_graph (S D : Set X) (f : X → X) (g : X → Option X)
    (graph : ∀ p ∈ S, ∀ q, g p = some q ↔ p ∈ D ∧ f p = q)
    (maps : Set.MapsTo f (S ∩ D) S)
    (n : ℕ) (p : X) (hp : p ∈ S) (q : X) :
    partialIterate g n p = some q ↔ p ∈ iteratedDomain S D f n ∧ f^[n] p = q := by
  induction n generalizing p with
  | zero => simp [partialIterate, iteratedDomain, hp]
  | succ n ih =>
    by_cases hD : p ∈ D
    · have first := (graph p hp (f p)).mpr ⟨hD, rfl⟩
      simpa only [partialIterate, first, iteratedDomain, Set.mem_inter_iff,
        Set.mem_preimage, hp, hD, true_and, Function.iterate_succ_apply] using
        ih (f p) (maps ⟨hp, hD⟩)
    · have first : g p = none := by
        cases h : g p with
        | none => rfl
        | some y => exact (hD ((graph p hp y).mp h).1).elim
      simp [partialIterate, first, iteratedDomain, hD]

variable [TopologicalSpace X]

theorem iteratedDomain_continuous (S D : Set X) (f : X → X)
    (cont : ContinuousOn f (S ∩ D)) (n : ℕ) :
    ContinuousOn (f^[n]) (iteratedDomain S D f n) := by
  induction n with
  | zero => exact continuous_id.continuousOn
  | succ n ih => exact ih.comp_inter cont

theorem iteratedDomain_open (S D : Set X) (f : X → X)
    (hopen : ∃ V : Set X, IsOpen V ∧ S ∩ V = S ∩ D)
    (maps : Set.MapsTo f (S ∩ D) S)
    (cont : ContinuousOn f (S ∩ D)) (n : ℕ) :
    ∃ V : Set X, IsOpen V ∧ S ∩ V = iteratedDomain S D f n := by
  induction n with
  | zero => exact ⟨Set.univ, isOpen_univ, Set.inter_univ S⟩
  | succ n ih =>
    obtain ⟨U, hU, domain⟩ := hopen
    obtain ⟨V, hV, previous⟩ := ih
    obtain ⟨W, hW, preimage⟩ := continuousOn_iff'.mp cont V hV
    refine ⟨U ∩ W, hU.inter hW, ?_⟩
    rw [← Set.inter_assoc, domain, Set.inter_comm (S ∩ D) W, ← preimage,
      iteratedDomain, ← previous]
    exact Set.ext fun _ => ⟨fun h => ⟨h.2, maps h.2, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩

theorem iteratedDomain_open_of_isSome (S D : Set X) (f : X → X) (g : X → Option X)
    (graph : ∀ p ∈ S, ∀ q, g p = some q ↔ p ∈ D ∧ f p = q)
    (hopen : IsOpen {p | (g p).isSome = true})
    (maps : Set.MapsTo f (S ∩ D) S)
    (cont : ContinuousOn f (S ∩ D)) (n : ℕ) :
    ∃ V : Set X, IsOpen V ∧ S ∩ V = iteratedDomain S D f n := by
  refine iteratedDomain_open S D f ⟨_, hopen, ?_⟩ maps cont n
  apply Set.ext
  intro p
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
    exact ⟨hp, ((graph p hp q).mp hq).1⟩
  · rintro ⟨hp, hD⟩
    exact ⟨hp, Option.isSome_iff_exists.mpr ⟨f p, (graph p hp (f p)).mpr ⟨hD, rfl⟩⟩⟩

end Q476.Algo
