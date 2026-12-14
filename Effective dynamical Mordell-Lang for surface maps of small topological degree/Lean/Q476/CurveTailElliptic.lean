import Q476.CurveTailComplete
import Q476.CurveEllipticCodec
import Q476.CurveEllipticEscape

namespace Q476.CurveTailElliptic

open Q476.Algo Q476.CurveBranchSearch Q476.CurveEllipticGraph
open Q476.CurveEllipticCodec Filter

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

variable (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
  (accurate : CurveEllipticEscape.Accurate code error)

def trial (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ) (C H : DNF (Fin d) L)
    (x : NormalPoint L d) (s N : ℕ) (W : WeierstrassCurve L)
    (Q T : W.toAffine.Point) (S : List W.toAffine.Point)
    (R : DNF (Fin d ⊕ Fin 3) L) : Bool :=
  CurveEllipticEscape.check code error W Q T S (N-s) &&
    CurveTail.check charts j r C H x (point (W := W)) (graph T) R
      ((fun P => P + T)^[N-s] Q) S N

def verifier (accuracy : CurveEllipticEscape.Accurate code error) : Verifier L d where
  check charts j r C H x m N :=
    match Encodable.decode (α := ℕ × Word L d) m with
    | none => false
    | some (s,w) => decide (s ≤ N) &&
      CurveEllipticCodec.run (trial code error charts j r C H x s N) w
  safe charts j r C H x p inside run project m N h := by
    cases eq : Encodable.decode (α := ℕ × Word L d) m with
    | none => simp [eq] at h
    | some q =>
      obtain ⟨s,w⟩ := q
      simp only [eq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨W,ell,Q,T,S,R,ok⟩ := run_sound (trial code error charts j r C H (x 0) s N) w h.2
      let _ : W.IsElliptic := ell
      rw [trial, Bool.and_eq_true] at ok
      exact CurveTail.sound charts j r C H x p inside run project (point (W := W))
        point_injective (graph T) (fun P => P + T)
        (fun P => (holds_graph T P _).mpr rfl) R Q S s N h.1
        (CurveEllipticEscape.safe code error accuracy W Q T S _ ok.1) ok.2

theorem complete (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) (surface : Set (NormalPoint L d))
    (g : ReturnGeometry C H charts j r surface) (W : WeierstrassCurve L) [W.IsElliptic]
    (T : W.toAffine.Point) (t : CurveTail.Points C → W.toAffine.Point)
    (fibers : ∀ z, Set.Finite {P | t P = z})
    (rational : ∀ i, CurveRationalGraph.Rational (fun P : CurveTail.Points C => P.val)
      (fun P => point (t P) i))
    (law : ∀ᶠ P in cofinite, CurveTail.Good charts j C t (fun w => w + T) P) :
    (verifier code error accurate).Complete charts j r C H := by
  refine CurveTail.complete _ charts j r C H surface g (point (W := W)) point_injective
    (graph T) (fun w => w + T) (holds_graph T)
    t fibers rational law (fun Q => CurveEllipticEscape.check code error W Q T)
    (fun Q S => CurveEllipticEscape.complete code error accurate W Q T S) ?_
  intro x R Q S s N hs escape passed
  refine ⟨Encodable.encode (s, CurveEllipticCodec.encode W Q T S R), ?_⟩
  simp only [verifier, Encodable.encodek, decide_eq_true hs, run_encode, trial, escape,
    passed, Bool.and_self]

end Q476.CurveTailElliptic
