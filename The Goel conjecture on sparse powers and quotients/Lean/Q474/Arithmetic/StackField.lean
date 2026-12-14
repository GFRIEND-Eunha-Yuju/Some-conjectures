import Q474.Decision.FieldDecide
import OAI.NumberTheory.Transcendence.Effective.StandardCode

/-! Interpret the stack programs directly as the representation used by
the uniform field algorithms. Only equality needs the minimal relation. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

@[implicit_reducible] def fieldRep {K : Type*} [Field K] (a : K) : ERep K :=
  ⟨fun x => FIND p : Code, Represents a p x⟩

theorem effective_write :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT x : K, FIND p : Code, Represents a p x) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro (x,hx)
  eff_apply hx

theorem effective_read :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT p : Code, ALL (x : K) (_ : Represents a p x), getE x) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro p x h
  eff_change FIND q : Code, Represents a q x
  eff_use p
  · eff
  · exact h

theorem effective_ops :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      fieldOps K) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  unfold fieldOps ringOps semiringOps addOps mulOps
  repeat' eff_split
  · eff_apply effective_read K a [6] _ (zero a)
    eff
  · eff_intro x y
    eff_obtain p hp := effective_write K a x
    · eff
    eff_obtain q hq := effective_write K a y
    · eff
    eff_apply effective_read K a (binary 2 p q) _ (hp.add hq)
    unfold binary
    eff
  · eff_apply effective_read K a [1] _ (one a)
    eff
  · eff_intro x y
    eff_obtain p hp := effective_write K a x
    · eff
    eff_obtain q hq := effective_write K a y
    · eff
    eff_apply effective_read K a (binary 4 p q) _ (hp.mul hq)
    unfold binary
    eff
  · eff_intro x
    eff_obtain p hp := effective_write K a x
    · eff
    eff_apply effective_read K a (binary 3 [6] p) _
      (show Represents a _ (-x) by simpa only [zero_sub] using (zero a).sub hp)
    unfold binary
    eff
  · eff_intro x
    eff_obtain p hp := effective_write K a x
    · eff
    eff_apply effective_read K a (binary 5 [1] p) _
      (show Represents a _ x⁻¹ by simpa only [one_div] using (one a).div hp)
    unfold binary
    eff

theorem effective_equal :
    Eff (fun u : List Rational.Code × Code × Code => Rational.codeEqual u.1 u.2.1 u.2.2) :=
  eff_iff_computable.mpr Rational.codeEqual_primrec.to_comp

theorem effective_decEq :
    Can (ALL (K : Type*) [Field K] [CharZero K] (a : K),
      letI := fieldRep a
      INPUT rel : List Rational.Code, ALL (_ : Rational.Relation a rel), decEqE K) := by
  eff_intro K _ _ a
  let : ERep K := fieldRep a
  eff_intro rel hr x y
  eff_obtain p hp := effective_write K a x
  · eff
  eff_obtain q hq := effective_write K a y
  · eff
  eff_have : getE (Rational.codeEqual rel p q)
  · eff_apply effective_equal (rel,p,q)
    eff
  eff_via Rational.codeEqual rel p q = true
  · eff
  · exact propext (Rational.codeEqual_iff hr hp hq)

end
end Q474.Arithmetic.StackField
