import Q472.Geometry.Reduction

/-!
# Q472. Orbit comparison through coefficient representatives

Different coefficient vectors may evaluate to the same point. A finite
state can also carry the same label as another state. The input criterion
requires equality of the free coordinates and of the labels together to
characterize equality of the evaluated points. Schedules still use the
original finite state space, so equal labels need no common transition.
-/

namespace Q472.Presentation.Labelled

open Q472.Geometry.Reduction (Orbit Schedule index label lifted quotient_eq lifted_eq)

variable {G S H : Type*} [AddCommGroup G] [Fintype S] {r : ℕ}
variable {π : G →+ (Fin r → ℤ)} {q : G → S} {a b : Orbit π q}

theorem point_eq_iff (f : G → H) (τ : S → H)
    (h : ∀ x y : G, f x = f y ↔ π x = π y ∧ τ (q x) = τ (q y))
    (s : Schedule a) (t : Schedule b) (i : Fin s.size) (j : Fin t.size) (k l : ℕ) :
    f (a.advance^[index s i k] a.initial) = f (b.advance^[index t j l] b.initial) ↔
      τ (label s i) = τ (label t j) ∧ lifted s i k = lifted t j l := by
  rw [h, quotient_eq s i k, quotient_eq t j l, lifted_eq s i k, lifted_eq t j l]
  constructor
  · rintro ⟨hπ, hτ⟩
    exact ⟨hτ, congrArg (fun z : Fin r → ℤ => (z, (1 : ℤ))) hπ⟩
  · rintro ⟨hτ, hp⟩
    exact ⟨congrArg Prod.fst hp, hτ⟩

theorem hit_iff (f : G → H) (τ : S → H)
    (h : ∀ x y : G, f x = f y ↔ π x = π y ∧ τ (q x) = τ (q y))
    (s : Schedule a) (t : Schedule b) :
    (∃ n m : ℕ, f (a.advance^[n] a.initial) = f (b.advance^[m] b.initial)) ↔
      ∃ i : Fin s.size, ∃ j : Fin t.size, τ (label s i) = τ (label t j) ∧
        ∃ k l : ℕ, lifted s i k = lifted t j l := by
  constructor
  · rintro ⟨n, m, heq⟩
    obtain ⟨i, k, hn⟩ := s.covers n
    obtain ⟨j, l, hm⟩ := t.covers m
    rw [hn, hm] at heq
    obtain ⟨hτ, hp⟩ := (point_eq_iff f τ h s t i j k l).mp heq
    exact ⟨i, j, hτ, k, l, hp⟩
  · rintro ⟨i, j, hτ, k, l, hp⟩
    exact ⟨index s i k, index t j l, (point_eq_iff f τ h s t i j k l).mpr ⟨hτ, hp⟩⟩

end Q472.Presentation.Labelled
