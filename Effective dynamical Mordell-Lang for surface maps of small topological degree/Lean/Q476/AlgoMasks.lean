import Mathlib

/-! Recover irreducible components using traces of nonvanishing sets on one
finite sample. Only intersections of two or three supports are tested. -/

namespace Q476.Algo

/-- The supports need not be contained in the union of the components.
Pair and triple tests are made on this union; point separation is ambient. -/
structure MaskModel (Y : Type*) (P : Type*) (C : Type*) (S : Type*) [Fintype S] where
  part : C → Set Y
  support : P → Set Y
  sample : S → Y
  pair : ∀ p q, (∃ s, sample s ∈ support p ∧ sample s ∈ support q) ↔
    ∃ c, ∃ y ∈ part c, y ∈ support p ∧ y ∈ support q
  triple : ∀ p q r, (∃ s, sample s ∈ support p ∧ sample s ∈ support q ∧ sample s ∈ support r) ↔
    ∃ c, ∃ y ∈ part c, y ∈ support p ∧ y ∈ support q ∧ y ∈ support r
  irreducible : ∀ c p q r,
    (part c ∩ support p).Nonempty → (part c ∩ support q).Nonempty →
    (part c ∩ support r).Nonempty →
    ∃ y ∈ part c, y ∈ support p ∧ y ∈ support q ∧ y ∈ support r
  isolate : ∀ c, ∃ p, ∀ b, (part b ∩ support p).Nonempty ↔ b = c
  separate : ∀ c y, y ∉ part c → ∃ p, y ∈ support p ∧ ¬ (part c ∩ support p).Nonempty

namespace MaskModel

variable {Y : Type*} {P : Type*} {C : Type*} {S : Type*} [Fintype S]
variable (m : MaskModel Y P C S)

def mask (p : P) : Set S := {s | m.sample s ∈ m.support p}

def Realized (T : Set S) : Prop := ∃ p, m.mask p = T

/-- All quantifiers in the intersection condition range over finite masks. -/
def Good (T : Set S) : Prop :=
  m.Realized T ∧ T.Nonempty ∧
    ∀ A B : Set S, m.Realized A → m.Realized B →
      (T ∩ A).Nonempty → (T ∩ B).Nonempty → (T ∩ A ∩ B).Nonempty

def Represents (T : Set S) (c : C) : Prop :=
  ∃ p, m.mask p = T ∧ ∀ b, (m.part b ∩ m.support p).Nonempty ↔ b = c

theorem pair_iff (p q : P) :
    (m.mask p ∩ m.mask q).Nonempty ↔
      ∃ c, (m.part c ∩ m.support p).Nonempty ∧ (m.part c ∩ m.support q).Nonempty := by
  constructor
  · rintro ⟨s, hp, hq⟩
    obtain ⟨c, y, hy, h₁, h₂⟩ := (m.pair p q).mp ⟨s, hp, hq⟩
    exact ⟨c, ⟨y, hy, h₁⟩, ⟨y, hy, h₂⟩⟩
  · rintro ⟨c, hp, hq⟩
    obtain ⟨y, hy, h₁, h₂, _⟩ := m.irreducible c p q q hp hq hq
    exact (m.pair p q).mpr ⟨c, y, hy, h₁, h₂⟩

theorem triple_iff (p q r : P) :
    (m.mask p ∩ m.mask q ∩ m.mask r).Nonempty ↔
      ∃ c, (m.part c ∩ m.support p).Nonempty ∧ (m.part c ∩ m.support q).Nonempty ∧
        (m.part c ∩ m.support r).Nonempty := by
  constructor
  · rintro ⟨s, ⟨hp, hq⟩, hr⟩
    obtain ⟨c, y, hy, h₁, h₂, h₃⟩ := (m.triple p q r).mp ⟨s, hp, hq, hr⟩
    exact ⟨c, ⟨y, hy, h₁⟩, ⟨y, hy, h₂⟩, ⟨y, hy, h₃⟩⟩
  · rintro ⟨c, hp, hq, hr⟩
    obtain ⟨s, h₁, h₂, h₃⟩ :=
      (m.triple p q r).mpr ⟨c, m.irreducible c p q r hp hq hr⟩
    exact ⟨s, ⟨h₁, h₂⟩, h₃⟩

/-- Intersecting a representative with another mask tests whether the
corresponding support meets the represented component. -/
theorem meets_iff {T : Set S} {c : C} (ht : m.Represents T c) (q : P) :
    (T ∩ m.mask q).Nonempty ↔ (m.part c ∩ m.support q).Nonempty := by
  obtain ⟨p, rfl, isolates⟩ := ht
  rw [m.pair_iff]
  constructor
  · rintro ⟨b, hp, hq⟩
    exact (isolates b).mp hp ▸ hq
  · intro hq
    exact ⟨c, (isolates c).mpr rfl, hq⟩

theorem same_component {T U : Set S} {c b : C}
    (ht : m.Represents T c) (hu : m.Represents U b) :
    (T ∩ U).Nonempty ↔ c = b := by
  obtain ⟨q, rfl, isolates⟩ := hu
  exact (m.meets_iff ht q).trans (isolates c)

theorem good_of_represents {T : Set S} {c : C} (ht : m.Represents T c) :
    m.Good T := by
  obtain ⟨p, rfl, isolates⟩ := ht
  have hp := (isolates c).mpr rfl
  have rep : m.Represents (m.mask p) c := ⟨p, rfl, isolates⟩
  obtain ⟨s, hs⟩ := (m.pair_iff p p).mpr ⟨c, hp, hp⟩
  refine ⟨⟨p, rfl⟩, ⟨s, hs.1⟩, ?_⟩
  rintro A B ⟨q, rfl⟩ ⟨r, rfl⟩ hq hr
  exact (m.triple_iff p q r).mpr
    ⟨c, hp, (m.meets_iff rep q).mp hq, (m.meets_iff rep r).mp hr⟩

theorem represents_of_good {T : Set S} (ht : m.Good T) :
    ∃ c, m.Represents T c := by
  obtain ⟨⟨p, rfl⟩, ⟨s, hs⟩, test⟩ := ht
  obtain ⟨c, hc, _⟩ := (m.pair_iff p p).mp ⟨s, hs, hs⟩
  refine ⟨c, p, rfl, ?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨q, hq⟩ := m.isolate b
    obtain ⟨r, hr⟩ := m.isolate c
    have pq := (m.pair_iff p q).mpr ⟨b, hb, (hq b).mpr rfl⟩
    have pr := (m.pair_iff p r).mpr ⟨c, hc, (hr c).mpr rfl⟩
    obtain ⟨a, _, haq, har⟩ := (m.triple_iff p q r).mp
      (test (m.mask q) (m.mask r) ⟨q, rfl⟩ ⟨r, rfl⟩ pq pr)
    exact ((hq a).mp haq).symm.trans ((hr a).mp har)
  · rintro rfl
    exact hc

theorem good_iff_unique (T : Set S) : m.Good T ↔ ∃! c, m.Represents T c := by
  constructor
  · intro ht
    obtain ⟨c, hc⟩ := m.represents_of_good ht
    obtain ⟨s, hs⟩ := ht.2.1
    exact ⟨c, hc, fun _ hb => (m.same_component hb hc).mp ⟨s, hs, hs⟩⟩
  · rintro ⟨c, hc, _⟩
    exact m.good_of_represents hc

theorem exists_representative (c : C) : ∃ T, m.Good T ∧ m.Represents T c := by
  obtain ⟨p, isolates⟩ := m.isolate c
  have ht : m.Represents (m.mask p) c := ⟨p, rfl, isolates⟩
  exact ⟨m.mask p, m.good_of_represents ht, ht⟩

theorem point_iff {T : Set S} {c : C} (ht : m.Represents T c) (y : Y) :
    y ∈ m.part c ↔ ¬ ∃ p, y ∈ m.support p ∧ ¬ (T ∩ m.mask p).Nonempty := by
  constructor
  · rintro hy ⟨p, hp, hmiss⟩
    exact hmiss ((m.meets_iff ht p).mpr ⟨y, hy, hp⟩)
  · intro h
    by_contra hy
    obtain ⟨p, hp, hmiss⟩ := m.separate c y hy
    exact h ⟨p, hp, fun hmeet => hmiss ((m.meets_iff ht p).mp hmeet)⟩

end MaskModel
end Q476.Algo
