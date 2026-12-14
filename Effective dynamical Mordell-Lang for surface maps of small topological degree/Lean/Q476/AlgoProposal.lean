import Q476.AlgoChecks
import Q476.AlgoEncoding

/-! Finite candidates for the search. Geometric degrees are used only to
produce a witness of success, never to evaluate the search predicate. -/

namespace Q476.Algo

open VectorCert

structure Proposal (K : Type*) (d : ℕ) where
  step : ℕ
  b : ℕ
  degree : ℕ
  triplePower : ℕ
  pairPower : ℕ
  projected : List (List (PolyExpr (Fin d) K))
  triples : List (Form K 2 d)
  pairs : List (Form K 1 d)

namespace Proposal

variable {K : Type*} {d : ℕ}

private abbrev Code (K : Type*) (d : ℕ) :=
  ℕ × ℕ × ℕ × ℕ × ℕ × List (List (PolyExpr (Fin d) K)) ×
    List (Form K 2 d) × List (Form K 1 d)

private def encode (p : Proposal K d) : Code K d :=
  (p.step, p.b, p.degree, p.triplePower, p.pairPower, p.projected, p.triples, p.pairs)

private def parse : Code K d → Option (Proposal K d)
  | (k,b,D,m,l,E,t,q) => some ⟨k,b,D,m,l,E,t,q⟩

instance [Encodable K] : Encodable (Proposal K d) :=
  Encodable.ofLeftInjection encode parse (fun _ => rfl)

section

variable {α : Type*} [Encodable α]

/-- Enumerate all codes, ignoring failures of the syntax parser. -/
def attempt (accept : α → Bool) (n : ℕ) : Bool :=
  match Encodable.decode (α := α) n with
  | none => false
  | some p => accept p

theorem stops (accept : α → Bool) (h : ∃ p, accept p = true) :
    ∃ n, attempt accept n = true := by
  obtain ⟨p, hp⟩ := h
  exact ⟨Encodable.encode p, by simp [attempt, Encodable.encodek, hp]⟩

def search (accept : α → Bool) (h : ∃ p, accept p = true) :
    {p : α // accept p = true} := by
  let n := Nat.find (stops accept h)
  have hn : attempt accept n = true := Nat.find_spec (stops accept h)
  match he : Encodable.decode (α := α) n with
  | none => exact False.elim (by simp [attempt, he] at hn)
  | some p => exact ⟨p, by simpa [attempt, he] using hn⟩

end

variable [Encodable K] [Field K] [DecidableEq K] [CharZero K]

/-- The target and the projected exceptional equations are checked together.
Requiring a point outside their union excludes vacuous proper-locus tests. -/
def geometricTests (charts : List (Fin d → PolyExpr (Fin d) K))
    (surface : DNF (Fin d) K) (target : List (PolyExpr (Fin d) K))
    (p : Proposal K d) : Bool :=
  let E := exceptionFormula target p.projected
  GeometricSearch.sat (DNF.inter surface (DNF.compl E)) &&
    tripleTest charts surface E p.step p.b p.triplePower p.triples &&
    pairTest charts surface E (p.step * (p.degree + 1)) p.pairPower p.pairs

theorem geometricTests_iff (charts : List (Fin d → PolyExpr (Fin d) K))
    (surface : DNF (Fin d) K) (target : List (PolyExpr (Fin d) K))
    (p : Proposal K d) :
    geometricTests charts surface target p = true ↔
      GeometricSearch.sat (DNF.inter surface (DNF.compl (exceptionFormula target p.projected))) = true ∧
      tripleTest charts surface (exceptionFormula target p.projected)
        p.step p.b p.triplePower p.triples = true ∧
      pairTest charts surface (exceptionFormula target p.projected)
        (p.step * (p.degree + 1)) p.pairPower p.pairs = true := by
  simp only [geometricTests, Bool.and_eq_true, and_assoc]

end Proposal
end Q476.Algo
