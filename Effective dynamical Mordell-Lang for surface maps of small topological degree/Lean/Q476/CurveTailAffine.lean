import Q476.CurveTailComplete
import Q476.CurveAffineExact

namespace Q476.CurveTailAffine

open Q476.Algo Q476.CurveBranchSearch Q476.CurveAffineCheck Filter

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

def verifier : Verifier L d where
  check charts j r C H x m N :=
    match Encodable.decode (α := ℕ × Certificate L d) m with
    | none => false
    | some (s,a,b,z,S,R) =>
      decide (s ≤ N) && CurveAffineExact.check a b z S (N-s) &&
        CurveTail.check charts j r C H x point (graph a b) R
          ((Option.map (fun w => a * w + b))^[N-s] z) S N
  safe charts j r C H x p inside run project m N h := by
    cases eq : Encodable.decode (α := ℕ × Certificate L d) m with
    | none => simp [eq] at h
    | some q =>
      obtain ⟨s,a,b,z,S,R⟩ := q
      simp only [eq, Bool.and_eq_true, decide_eq_true_eq] at h
      exact CurveTail.sound charts j r C H x p inside run project point
        point_injective (graph a b) (Option.map fun w => a * w + b)
        (fun w => (holds_graph a b w _).mpr rfl) R z S s N h.1.1
        (CurveAffineExact.safe a b z S _ h.1.2) h.2

theorem complete (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) (surface : Set (NormalPoint L d))
    (g : ReturnGeometry C H charts j r surface)
    (a b : L) (ha : a ≠ 0) (t : CurveTail.Points C → Option L)
    (fibers : ∀ z, Set.Finite {P | t P = z})
    (rational : ∀ i, CurveRationalGraph.Rational (fun P : CurveTail.Points C => P.val)
      (fun P => point (t P) i))
    (law : ∀ᶠ P in Filter.cofinite, CurveTail.Good charts j C t
      (Option.map fun w => a * w + b) P) :
    verifier.Complete charts j r C H := by
  refine CurveTail.complete verifier charts j r C H surface g point point_injective
    (graph a b) (Option.map fun w => a * w + b) (holds_graph a b)
    t fibers rational law (CurveAffineExact.check a b)
    (fun z S => CurveAffineExact.complete a b z S ha) ?_
  intro x R z S s N hs escape passed
  refine ⟨Encodable.encode ((s,a,b,z,S,R) : ℕ × Certificate L d), ?_⟩
  simp only [verifier, Encodable.encodek, decide_eq_true hs, escape, passed, Bool.and_self]

end Q476.CurveTailAffine
