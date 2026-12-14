import Q476.CurveRelationCheck
import Q476.CurveAffineEscape

namespace Q476.CurveAffineCheck

open Q476.Algo

variable {L : Type*} [Field L] {d : ℕ}

def point : Option L → Fin 2 → L
  | none => ![0, 0]
  | some x => ![1, x]

theorem point_injective : Function.Injective (point (L := L)) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases x <;> cases y <;> simp_all [point]

def graph (a b : L) : DNF (Fin 2 ⊕ Fin 2) L :=
  [⟨[.add (.var (.inr 0)) (.mul (.const (-1)) (.var (.inl 0))),
     .add (.var (.inr 1)) (.mul (.const (-1))
       (.add (.mul (.const a) (.var (.inl 1))) (.mul (.const b) (.var (.inl 0)))))], []⟩]

theorem holds_graph (a b : L) (z : Option L) (y : Fin 2 → L) :
    DNF.Holds (graph a b) (Sum.elim (point z) y) ↔
      y = point (z.map fun t => a * t + b) := by
  have ext (w : Fin 2 → L) : y = w ↔ y 0 = w 0 ∧ y 1 = w 1 := by
    refine ⟨fun h => ⟨congrFun h _, congrFun h _⟩, ?_⟩
    intro h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [ext]
  cases z <;> simp [DNF.Holds, Clause.Holds, graph, PolyExpr.value,
    point, ← sub_eq_add_neg, sub_eq_zero]
  intro _
  constructor <;> intro h <;> linear_combination h

abbrev Certificate (L : Type*) (d : ℕ) :=
  L × L × Option L × List (Option L) × DNF (Fin d ⊕ Fin 2) L

variable [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]

def candidate (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (code : Lˣ → ℕ) (c : L →+ ℚ) (q : Certificate L d) (N : ℕ) : Bool :=
  let (a, b, z, S, R) := q
  CurveAffineEscape.check code c a b z S N &&
    CurveRelationCheck.check charts j r C H x point (graph a b) R z S

def check (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (code : Lˣ → ℕ) (c : L →+ ℚ) (m N : ℕ) : Bool :=
  match Encodable.decode (α := Certificate L d) m with
  | none => false
  | some q => candidate charts j r C H x code c q N

variable [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]

theorem safe (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x p : ℕ → NormalPoint L d)
    (inside : ∀ n, DNF.Holds C (x n).val)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1)))
    (project : ∀ n, partialIterate (projectiveStep charts) r (x n) = some (p n))
    (code : Lˣ → ℕ) (accurate : CurveAffineEscape.Accurate code)
    (c : L →+ ℚ) (hc : c 1 ≠ 0)
    (m N : ℕ) (h : check charts j r C H (x 0) code c m N = true) :
    ∀ n ≥ N, ¬ DNF.Holds H (p n).val := by
  unfold check at h
  split at h
  · contradiction
  · rename_i q _
    obtain ⟨a, b, z, S, R⟩ := q
    rw [candidate, Bool.and_eq_true] at h
    have force := CurveRelationCheck.sound charts j r C H x p inside run project point
      point_injective (graph a b) (Option.map (fun y => a * y + b))
      (fun y => (holds_graph a b y _).mpr rfl) R z S h.2
    exact fun n hn hit => CurveAffineEscape.safe code accurate c hc a b z S N h.1 n hn
      (force n hit)

theorem complete (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (code : Lˣ → ℕ) (accurate : CurveAffineEscape.Accurate code)
    (c : L →+ ℚ) (hc : c 1 ≠ 0) (a b : L) (z : Option L)
    (S : List (Option L)) (R : DNF (Fin d ⊕ Fin 2) L)
    (ha : a ≠ 0)
    (injective : Function.Injective (fun n : ℕ => (Option.map (fun y => a * y + b))^[n] z))
    (valid : CurveRelationCheck.check charts j r C H x point (graph a b) R z S = true) :
    ∃ m N, check charts j r C H x code c m N = true := by
  obtain ⟨N, escape⟩ := CurveAffineEscape.complete code accurate c hc a b z S ha injective
  refine ⟨Encodable.encode ((a, b, z, S, R) : Certificate L d), N, ?_⟩
  simp only [check, Encodable.encodek, candidate, escape, valid, Bool.and_self]

end Q476.CurveAffineCheck
