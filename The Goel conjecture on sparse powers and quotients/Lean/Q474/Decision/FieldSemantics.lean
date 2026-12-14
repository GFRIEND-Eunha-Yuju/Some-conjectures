import Q474.Decision.FieldCompute
import Q474.Decision.ResidueState

namespace Q474.Decision.FieldCode

variable {K : Type*} [Field K] {a : K}

def SeriesRepresents (a : K) (input : List (List Code × Code)) (terms : List (List K × K)) :
    Prop :=
  List.Forall₂ (fun t u => List.Forall₂ (Represents a) t.1 u.1 ∧ Represents a t.2 u.2)
    input terms

def seriesValue (terms : List (List K × K)) (n : ℕ) : K :=
  (terms.map (fun t => Q474.Decision.horner (n : K) t.1 * t.2 ^ n)).sum

theorem natCode_represents (a : K) (n : ℕ) : Represents a (natCode n) (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero a
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add (one a)

theorem horner_represents {l : List Code} {cs : List K}
    (h : List.Forall₂ (Represents a) l cs) (n : ℕ) :
    Represents a (horner l n) (Q474.Decision.horner (n : K) cs) := by
  induction h with
  | nil => exact zero a
  | cons h _ ih => exact h.add ((natCode_represents a n).mul ih)

theorem evalSum_represents {input : List (List Code × Code)} {terms : List (List K × K)}
    (h : SeriesRepresents a input terms) (n : ℕ) :
    Represents a (evalSum input n) (seriesValue terms n) := by
  unfold SeriesRepresents at h
  induction h with
  | nil => exact zero a
  | cons h _ ih =>
    simp only [seriesValue, List.map_cons, List.sum_cons]
    exact ((horner_represents h.1 n).mul (h.2.pow n)).add ih

theorem represents_unique {p : Code} {x y : K}
    (hx : Represents a p x) (hy : Represents a p y) : x = y := by
  exact (List.cons.inj ((hx []).symm.trans (hy []))).1

theorem series_coverage (all : ∀ x : K, ∃ p : Code, Represents a p x)
    (terms : List (List K × K)) : ∃ input, SeriesRepresents a input terms := by
  have aux : ∀ cs : List K, ∃ l : List Code, List.Forall₂ (Represents a) l cs := by
    intro cs
    induction cs with
    | nil => exact ⟨[], .nil⟩
    | cons c cs ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨p, hp⟩ := all c
      exact ⟨p :: l, .cons hp hl⟩
  induction terms with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons t terms ih =>
    obtain ⟨input, hi⟩ := ih
    obtain ⟨l, hl⟩ := aux t.1
    obtain ⟨p, hp⟩ := all t.2
    exact ⟨(l,p) :: input, List.Forall₂.cons ⟨hl, hp⟩ hi⟩

end Q474.Decision.FieldCode
