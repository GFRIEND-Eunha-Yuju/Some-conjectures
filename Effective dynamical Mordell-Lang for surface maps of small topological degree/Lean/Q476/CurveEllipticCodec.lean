import Q476.CurveRelationCheck
import Q476.CurveEllipticGraph

/-! Encode a curve and finitely many marked points without a field of
definition or a point-membership oracle in the certificate. -/

namespace Q476.CurveEllipticCodec

open Q476.Algo WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L] {d : ℕ}

abbrev Word (L : Type*) (d : ℕ) :=
  L × L × L × L × L × Option (L × L) × Option (L × L) ×
    List (Option (L × L)) × DNF (Fin d ⊕ Fin 3) L

def write {W : WeierstrassCurve L} : W.toAffine.Point → Option (L × L)
  | .zero => none
  | .some x y _ => some (x, y)

private def test (W : WeierstrassCurve L) (x y : L) :
    Decidable (W.toAffine.Nonsingular x y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  infer_instance

def read (W : WeierstrassCurve L) : Option (L × L) → W.toAffine.Point
  | none => 0
  | some (x, y) =>
    let _ := test W x y
    if h : W.toAffine.Nonsingular x y then .some x y h else 0

theorem read_write (W : WeierstrassCurve L) (Q : W.toAffine.Point) :
    read W (write Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [write, read, dite_eq_left h]

theorem read_list (W : WeierstrassCurve L) (S : List W.toAffine.Point) :
    (S.map write).map (read W) = S := by
  induction S with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.map_cons, read_write, ih]

def encode (W : WeierstrassCurve L) (Q T : W.toAffine.Point) (S : List W.toAffine.Point)
    (R : DNF (Fin d ⊕ Fin 3) L) : Word L d :=
  (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, write Q, write T, S.map write, R)

def run (check : ∀ W : WeierstrassCurve L, W.toAffine.Point → W.toAffine.Point →
    List W.toAffine.Point → DNF (Fin d ⊕ Fin 3) L → Bool) (word : Word L d) : Bool :=
  let (a₁, a₂, a₃, a₄, a₆, q, t, s, R) := word
  let W : WeierstrassCurve L := ⟨a₁, a₂, a₃, a₄, a₆⟩
  decide (W.Δ ≠ 0) && check W (read W q) (read W t) (s.map (read W)) R

theorem run_sound (check : ∀ W : WeierstrassCurve L, W.toAffine.Point → W.toAffine.Point →
    List W.toAffine.Point → DNF (Fin d ⊕ Fin 3) L → Bool) (word : Word L d)
    (ok : run check word = true) :
    ∃ W : WeierstrassCurve L, W.IsElliptic ∧
      ∃ Q T S R, check W Q T S R = true := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆, q, t, s, R⟩ := word
  let W : WeierstrassCurve L := ⟨a₁, a₂, a₃, a₄, a₆⟩
  simp only [run, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨W, ⟨isUnit_iff_ne_zero.mpr ok.1⟩, _, _, _, _, ok.2⟩

theorem run_encode (check : ∀ W : WeierstrassCurve L, W.toAffine.Point → W.toAffine.Point →
    List W.toAffine.Point → DNF (Fin d ⊕ Fin 3) L → Bool)
    (W : WeierstrassCurve L) [W.IsElliptic] (Q T : W.toAffine.Point)
    (S : List W.toAffine.Point) (R : DNF (Fin d ⊕ Fin 3) L) :
    run check (encode W Q T S R) = check W Q T S R := by
  change (decide (W.Δ ≠ 0) && check W (read W (write Q)) (read W (write T))
    ((S.map write).map (read W)) R) = _
  rw [decide_eq_true W.isUnit_Δ.ne_zero, Bool.true_and, read_write, read_write, read_list]

end Q476.CurveEllipticCodec
