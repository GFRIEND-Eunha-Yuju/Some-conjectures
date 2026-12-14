import Mathlib

/-!
Finite search in the two-exponential case of Section 3.
The order of the left roots stays fixed. Each right ordering receives its own
list of possible parameter values. For a nonzero polynomial this can be a list
of roots. For an identity on a nonempty interval one feasible point suffices.
The production and coverage of these lists are separate arithmetic inputs.
-/

namespace Q472.Decision.Matching

variable {α β γ V : Type*}

/-- The length test prevents zip from hiding unmatched roots. -/
def Accepts (left : List α) (ordered : List β)
    (legal : γ → Bool) (check : γ → α → β → Bool) (t : γ) : Prop :=
  left.length = ordered.length ∧ legal t = true ∧
    ∀ p ∈ left.zip ordered, check t p.1 p.2 = true

/-- The candidate generator is evaluated only for equal-length orderings. -/
def search (left : List α) (right : List β)
    (candidates : List β → List γ) (legal : γ → Bool)
    (check : γ → α → β → Bool) : Bool :=
  right.permutations.any fun ordered =>
    (left.length == ordered.length) &&
      (candidates ordered).any fun t =>
        legal t && (left.zip ordered).all fun p => check t p.1 p.2

theorem search_iff (left : List α) (right : List β)
    (candidates : List β → List γ) (legal : γ → Bool)
    (check : γ → α → β → Bool) :
    search left right candidates legal check = true ↔
      ∃ ordered : List β, ordered.Perm right ∧ left.length = ordered.length ∧
        ∃ t ∈ candidates ordered, legal t = true ∧
          ∀ p ∈ left.zip ordered, check t p.1 p.2 = true := by
  simp only [search, List.any_eq_true, List.mem_permutations,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true]

/-- Completeness only requires one representative of each feasible branch. -/
theorem search_complete_iff (left : List α) (right : List β)
    (candidates : List β → List γ) (legal : γ → Bool)
    (check : γ → α → β → Bool)
    (cover : ∀ ordered : List β, ordered.Perm right →
      (∃ t, Accepts left ordered legal check t) →
        ∃ t ∈ candidates ordered, Accepts left ordered legal check t) :
    search left right candidates legal check = true ↔
      ∃ ordered : List β, ordered.Perm right ∧
        ∃ t, Accepts left ordered legal check t := by
  rw [search_iff]
  constructor
  · rintro ⟨ordered, hp, hlen, t, _, ht, hall⟩
    exact ⟨ordered, hp, t, hlen, ht, hall⟩
  · rintro ⟨ordered, hp, ht⟩
    obtain ⟨t, hm, hlen, hlegal, hall⟩ := cover ordered hp ht
    exact ⟨ordered, hp, hlen, t, hm, hlegal, hall⟩

/-- A bijection of root index types supplies an ordering in the search.
The lists enumerate each index exactly once. -/
theorem ordering_of_equiv (left : List α) (right : List β)
    (hl : left.Nodup) (hr : right.Nodup)
    (el : ∀ a, a ∈ left) (er : ∀ b, b ∈ right)
    (e : α ≃ β) (legal : γ → Bool) (check : γ → α → β → Bool)
    (t : γ) (ht : legal t = true) (he : ∀ a, check t a (e a) = true) :
    ∃ ordered : List β, ordered.Perm right ∧ Accepts left ordered legal check t := by
  refine ⟨left.map e, ?_, by simp, ht, ?_⟩
  · apply (List.perm_ext_iff_of_nodup (hl.map e.injective) hr).mpr
    intro b
    exact ⟨fun _ => er b, fun _ =>
      List.mem_map.mpr ⟨e.symm b, el _, e.apply_symm_apply b⟩⟩
  · clear hl el
    induction left with
    | nil => simp
    | cons a xs ih =>
      intro p hp
      change p ∈ (a, e a) :: xs.zip (xs.map e) at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact he a
      · exact ih p hp

/-- Summing every aligned pair is valid even if some summands repeat. -/
theorem sum_eq_of_pairs [AddCommMonoid V] (f : α → V) (g : β → V)
    (left : List α) (ordered : List β)
    (hlen : left.length = ordered.length)
    (hall : ∀ p ∈ left.zip ordered, f p.1 = g p.2) :
    (left.map f).sum = (ordered.map g).sum := by
  induction left generalizing ordered with
  | nil =>
    cases ordered with
    | nil => rfl
    | cons b bs => simp at hlen
  | cons a xs ih =>
    cases ordered with
    | nil => simp at hlen
    | cons b bs =>
      have head : f a = g b := hall (a, b) (by simp)
      have tail : (xs.map f).sum = (bs.map g).sum := by
        apply ih bs (by simpa using hlen)
        intro p hp
        exact hall p (by simp [hp])
      simp only [List.map_cons, List.sum_cons, head, tail]

/-- Accepted pair equations imply the original vector equality, including
when a matching is found inside the exceptional box. -/
theorem search_sound [AddCommMonoid V]
    (left : List α) (right : List β)
    (candidates : List β → List γ) (legal : γ → Bool)
    (check : γ → α → β → Bool) (f : γ → α → V) (g : γ → β → V)
    (correct : ∀ t a b, check t a b = true → f t a = g t b)
    (h : search left right candidates legal check = true) :
    ∃ t, legal t = true ∧ (left.map (f t)).sum = (right.map (g t)).sum := by
  obtain ⟨ordered, hp, hlen, t, _, ht, hall⟩ :=
    (search_iff left right candidates legal check).mp h
  refine ⟨t, ht, ?_⟩
  calc
    (left.map (f t)).sum = (ordered.map (g t)).sum :=
      sum_eq_of_pairs (f t) (g t) left ordered hlen
        (fun p hmem => correct t p.1 p.2 (hall p hmem))
    _ = (right.map (g t)).sum := (hp.map (g t)).sum_eq

end Q472.Decision.Matching
