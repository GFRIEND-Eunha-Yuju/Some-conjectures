import Mathlib

/-!
# List codes for roots of monic polynomials

The coefficients run from the constant term upwards. The leading coefficient
is implicitly one. The empty code requests a root of X.
-/

namespace Q476.Algo.Closure

open Polynomial

def horner {R : Type*} [CommRing R] (x : R) (cs : List R) : R :=
  cs.foldr (fun c y => c + x * y) 1

def rootVal {R : Type*} [CommRing R] (x : R) (cs : List R) : R :=
  if cs.isEmpty then x else horner x cs

theorem exists_horner_polynomial {A R : Type*} [CommRing A] [Nontrivial A]
    [CommRing R] (f : A →+* R) (cs : List A) :
    ∃ p : A[X], p.Monic ∧ p.natDegree = cs.length ∧
      ∀ x : R, p.eval₂ f x = horner x (cs.map f) := by
  induction cs with
  | nil => exact ⟨1, monic_one, natDegree_one, fun x => by simp [horner]⟩
  | cons c cs ih =>
    obtain ⟨p, hp, hd, he⟩ := ih
    refine ⟨C c + X * p, ?_, ?_, ?_⟩
    · apply (monic_X.mul hp).add_of_right
      apply lt_of_le_of_lt degree_C_le
      apply natDegree_pos_iff_degree_pos.mp
      rw [natDegree_X_mul hp.ne_zero]
      exact Nat.succ_pos _
    · rw [natDegree_C_add, natDegree_X_mul hp.ne_zero, hd, List.length_cons]
    · intro x
      rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, he]
      rfl

theorem exists_rootVal {R : Type*} [Field R] [IsAlgClosed R] (cs : List R) :
    ∃ x : R, rootVal x cs = 0 := by
  cases cs with
  | nil => exact ⟨0, rfl⟩
  | cons c cs =>
    obtain ⟨p, _, hd, he⟩ := exists_horner_polynomial (RingHom.id R) (c :: cs)
    have hpos : 0 < p.natDegree := by rw [hd, List.length_cons]; exact Nat.succ_pos _
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hpos).ne'
    refine ⟨x, ?_⟩
    change p.eval x = 0 at hx
    have h : p.eval x = horner x ((c :: cs).map id) := he x
    rw [List.map_id] at h
    exact h.symm.trans hx

end Q476.Algo.Closure
