import Q476.AlgoMasks

/-! Enumerate traces on a finite sample. The input list may repeat indices.
Realizability is checked before the pairwise intersection tests. -/

namespace Q476.Algo

variable {S : Type*} [DecidableEq S]

def allMasks : List S → List (Finset S)
  | [] => [∅]
  | s :: ss =>
    let rest := allMasks ss
    rest ++ rest.map (fun T => insert s T)

theorem allMasks_complete (indices : List S) (T : Finset S)
    (cover : ∀ s ∈ T, s ∈ indices) : T ∈ allMasks indices := by
  induction indices generalizing T with
  | nil =>
    have h : T = ∅ := by
      ext s
      simp
      intro hs
      simpa using cover s hs
    simp [allMasks, h]
  | cons s ss ih =>
    rw [allMasks]
    apply List.mem_append.mpr
    by_cases hs : s ∈ T
    · right
      refine List.mem_map.mpr ⟨T.erase s, ih (T.erase s) ?_, Finset.insert_erase hs⟩
      intro a ha
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
      exact (List.mem_cons.mp (cover a hm)).resolve_left hne
    · left
      apply ih T
      intro a ha
      exact (List.mem_cons.mp (cover a ha)).resolve_left (fun heq => hs (heq ▸ ha))

def checkMask (candidates : List (Finset S)) (T : Finset S) : Bool :=
  decide (T ≠ ∅) && candidates.all fun A => candidates.all fun B =>
    decide (T ∩ A ≠ ∅ → T ∩ B ≠ ∅ → T ∩ A ∩ B ≠ ∅)

theorem checkMask_iff (candidates : List (Finset S)) (T : Finset S) :
    checkMask candidates T = true ↔ (T : Set S).Nonempty ∧
      ∀ A ∈ candidates, ∀ B ∈ candidates,
        ((T : Set S) ∩ (A : Set S)).Nonempty → ((T : Set S) ∩ (B : Set S)).Nonempty →
        ((T : Set S) ∩ (A : Set S) ∩ (B : Set S)).Nonempty := by
  have nonempty (A : Finset S) : (A : Set S).Nonempty ↔ A ≠ ∅ :=
    Finset.nonempty_iff_ne_empty
  simp only [checkMask, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ← Finset.coe_inter, nonempty]

def goodMasks (indices : List S) (realized : Finset S → Bool) : List (Finset S) :=
  let candidates := (allMasks indices).filter realized
  candidates.filter (checkMask candidates)

namespace MaskModel

variable {Y : Type*} {P : Type*} {C : Type*} [Fintype S] (m : MaskModel Y P C S)

theorem mem_goodMasks_iff (indices : List S) (cover : ∀ s, s ∈ indices)
    (realized : Finset S → Bool)
    (correct : ∀ T, realized T = true ↔ m.Realized (T : Set S)) (T : Finset S) :
    T ∈ goodMasks indices realized ↔ m.Good (T : Set S) := by
  let candidates := (allMasks indices).filter realized
  have member (A : Finset S) : A ∈ candidates ↔ m.Realized (A : Set S) := by
    change A ∈ (allMasks indices).filter realized ↔ _
    rw [List.mem_filter, correct, and_iff_right (allMasks_complete indices A (fun s _ => cover s))]
  have finiteMask (A : Set S) : ∃ B : Finset S, (B : Set S) = A := by
    classical
    refine ⟨Finset.univ.filter (fun s => s ∈ A), ?_⟩
    ext s
    simp
  change T ∈ candidates.filter (checkMask candidates) ↔ _
  rw [List.mem_filter, member T, checkMask_iff]
  constructor
  · rintro ⟨ht, hn, test⟩
    refine ⟨ht, hn, ?_⟩
    intro A B ha hb
    obtain ⟨a, rfl⟩ := finiteMask A
    obtain ⟨b, rfl⟩ := finiteMask B
    exact test a ((member a).mpr ha) b ((member b).mpr hb)
  · rintro ⟨ht, hn, test⟩
    exact ⟨ht, hn, fun A ha B hb =>
      test (A : Set S) (B : Set S) ((member A).mp ha) ((member B).mp hb)⟩

theorem component_in_goodMasks (indices : List S) (cover : ∀ s, s ∈ indices)
    (realized : Finset S → Bool)
    (correct : ∀ T, realized T = true ↔ m.Realized (T : Set S)) (c : C) :
    ∃ T ∈ goodMasks indices realized, m.Represents (T : Set S) c := by
  obtain ⟨A, ha, hc⟩ := m.exists_representative c
  classical
  let T := Finset.univ.filter (fun s => s ∈ A)
  have heq : (T : Set S) = A := by ext s; simp [T]
  refine ⟨T, (m.mem_goodMasks_iff indices cover realized correct T).mpr ?_, ?_⟩
  · rw [heq]
    exact ha
  · rw [heq]
    exact hc

end MaskModel
end Q476.Algo
