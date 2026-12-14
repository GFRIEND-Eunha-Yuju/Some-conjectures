import Q472Search.ExecutableConfig

/-!
The certificate records a stage k and a proposed value a. The checker uses
only bounded computation. Requiring failure at all earlier stages certifies
the exact output of the search.
-/

namespace Q472Search.Executable

private def first (i : ℕ × ℕ) : Part ℕ :=
  Nat.rfind (fun k => (step i k).isSome)

private theorem first_dom (i : ℕ × ℕ) : (first i).Dom :=
  (halts i).1

def firstStage (i : ℕ × ℕ) : ℕ := (first i).get (first_dom i)

def certificate (i : ℕ × ℕ) : ℕ × ℕ :=
  let k := firstStage i
  (k, (step i k).getD 0)

def verify (i : ℕ × ℕ) (k a : ℕ) : Bool :=
  (step i k == some a) && (List.range k).all (fun m => !(step i m).isSome)

private theorem verify_iff (i : ℕ × ℕ) (k a : ℕ) :
    verify i k a = true ↔ step i k = some a ∧ k ∈ first i := by
  rw [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  have ok := Nat.mem_rfind (p := fun m => (step i m).isSome) (n := k)
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, ok.mpr ⟨⟨trivial, ?_⟩, ?_⟩⟩
    · change (step i k).isSome = true
      exact congrArg Option.isSome hk
    · intro m hm
      refine ⟨trivial, ?_⟩
      change (step i m).isSome = false
      simpa using hlt m (List.mem_range.mpr hm)
  · rintro ⟨hk, hmem⟩
    refine ⟨hk, ?_⟩
    intro m hm
    have he : (step i m).isSome = false :=
      ((ok.mp hmem).2 (m := m) (List.mem_range.mp hm)).2
    simp [he]

theorem certificate_verified (i : ℕ × ℕ) :
    verify i (certificate i).1 (certificate i).2 = true := by
  have hk : firstStage i ∈ first i := Part.get_mem (first_dom i)
  have ht : (step i (firstStage i)).isSome = true :=
    (Nat.rfind_spec (p := fun k => (step i k).isSome) hk).2
  apply (verify_iff _ _ _).mpr
  refine ⟨?_, hk⟩
  change step i (firstStage i) = some ((step i (firstStage i)).getD 0)
  cases e : step i (firstStage i) with
  | none => simp [e] at ht
  | some _ => rfl

theorem verify_eq {i : ℕ × ℕ} {k a : ℕ} (h : verify i k a = true) : a = bound i := by
  obtain ⟨ha, hk⟩ := (verify_iff _ _ _).mp h
  have hm : a ∈ search.solve (O := ℕ) i := by
    change a ∈ (first i).bind (fun n => (step i n : Part ℕ))
    exact Part.mem_bind_iff.mpr ⟨k, hk, Part.mem_coe.mpr ha⟩
  rw [search_eq] at hm
  exact Part.mem_unique hm (bound_mem i)

theorem verify_sound {i : ℕ × ℕ} {k a : ℕ} (h : verify i k a = true)
    (c : Context) : ¬ Bad c i a := by
  rw [verify_eq h]
  exact bound_sound c i

theorem certificate_eq (i : ℕ × ℕ) : (certificate i).2 = run i :=
  (verify_eq (certificate_verified i)).trans (run_eq i).symm

end Q472Search.Executable
