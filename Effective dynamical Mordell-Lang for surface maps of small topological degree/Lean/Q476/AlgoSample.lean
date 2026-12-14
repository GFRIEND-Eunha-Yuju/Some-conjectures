import Mathlib

/-! Greedy sampling for a finite-dimensional family of functions.
The executable part only needs a witness finder and a natural number bound. -/

namespace Q476.Algo.Sample

variable {X K V : Type*}

/-- The list is stored in reverse discovery order. -/
def collect (find : List X → Option X) : ℕ → List X → List X
  | 0, S => S
  | n + 1, S =>
    match find S with
    | none => S
    | some p => collect find n (p :: S)

def sample (find : List X → Option X) (bound : ℕ) : List X :=
  collect find bound []

variable [Field K] [AddCommGroup V] [Module K V]

def Witness (E : Set X) (eval : X → V →ₗ[K] K) (S : List X) (p : X) : Prop :=
  p ∈ E ∧ ∃ v : V, (∀ q ∈ S, eval q v = 0) ∧ eval p v ≠ 0

structure Correct (E : Set X) (eval : X → V →ₗ[K] K)
    (find : List X → Option X) : Prop where
  sound : ∀ S p, find S = some p → Witness E eval S p
  complete : ∀ S, find S = none → ¬ ∃ p, Witness E eval S p

/-- Intersection of the kernels of the sampled linear forms. -/
def vanishing (eval : X → V →ₗ[K] K) (S : List X) : Submodule K V where
  carrier := {v | ∀ p ∈ S, eval p v = 0}
  zero_mem' := fun p _ => map_zero (eval p)
  add_mem' := by
    intro v w hv hw p hp
    rw [map_add, hv p hp, hw p hp, add_zero]
  smul_mem' := by
    intro a v hv p hp
    rw [map_smul, hv p hp, smul_zero]

variable [FiniteDimensional K V] {E : Set X} {eval : X → V →ₗ[K] K}
  {find : List X → Option X}

theorem rank_drop {S : List X} {p : X} (h : Witness E eval S p) :
    Module.finrank K (vanishing eval (p :: S)) < Module.finrank K (vanishing eval S) := by
  obtain ⟨_, v, hv, hp⟩ := h
  have hle : vanishing eval (p :: S) ≤ vanishing eval S := by
    intro w hw q hq
    exact hw q (List.mem_cons.mpr (.inr hq))
  apply lt_of_not_ge
  intro hge
  have heq := Submodule.eq_of_le_of_finrank_le hle hge
  have hmem : v ∈ vanishing eval (p :: S) := by
    rw [heq]
    exact hv
  exact hp (hmem p (by simp))

/-- With sufficient fuel the final list admits no further step, even when
the last successful step uses the last unit of fuel. -/
theorem collect_spec (h : Correct E eval find) (n : ℕ) (S : List X)
    (hS : ∀ p ∈ S, p ∈ E) (hn : Module.finrank K (vanishing eval S) ≤ n) :
    (collect find n S).length ≤ S.length + Module.finrank K (vanishing eval S) ∧
    (∀ p ∈ collect find n S, p ∈ E) ∧ find (collect find n S) = none := by
  induction n generalizing S with
  | zero =>
    rw [collect]
    refine ⟨Nat.le_add_right _ _, hS, ?_⟩
    cases hf : find S with
    | none => rfl
    | some p =>
      have hd := rank_drop (h.sound S p hf)
      omega
  | succ n ih =>
    rw [collect]
    cases hf : find S with
    | none => exact ⟨Nat.le_add_right _ _, hS, hf⟩
    | some p =>
      have hw := h.sound S p hf
      have hd := rank_drop hw
      have hmem : ∀ q ∈ p :: S, q ∈ E := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hw.1
        · exact hS q hq
      obtain ⟨hlen, hall, hstop⟩ := ih (p :: S) hmem (by omega)
      refine ⟨hlen.trans ?_, hall, hstop⟩
      rw [List.length_cons]
      omega

theorem sample_stops (h : Correct E eval find) (bound : ℕ)
    (hb : Module.finrank K V ≤ bound) : find (sample find bound) = none :=
  (collect_spec h bound [] (by simp)
    ((Submodule.finrank_le (vanishing eval [])).trans hb)).2.2

theorem sample_spec (h : Correct E eval find) (bound : ℕ)
    (hb : Module.finrank K V ≤ bound) :
    (sample find bound).length ≤ Module.finrank K V ∧
    (∀ p ∈ sample find bound, p ∈ E) ∧
    (∀ v : V, (∀ p ∈ sample find bound, eval p v = 0) ↔ ∀ p ∈ E, eval p v = 0) := by
  have hdim := Submodule.finrank_le (vanishing eval [])
  obtain ⟨hlen, hall, hstop⟩ := collect_spec h bound [] (by simp) (hdim.trans hb)
  rw [List.length_nil, zero_add] at hlen
  refine ⟨hlen.trans hdim, hall, ?_⟩
  intro v
  constructor
  · intro hv p hp
    by_contra hne
    exact h.complete _ hstop ⟨p, hp, v, hv, hne⟩
  · exact fun hv p hp => hv p (hall p hp)

end Q476.Algo.Sample
