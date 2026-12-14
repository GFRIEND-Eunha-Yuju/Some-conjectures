import Mathlib

/-! Computable inversion in an enumerable integral domain integral over a field. -/

namespace Q476.Algo.Closure

section

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  [Encodable R] (h : ∀ x : R, IsIntegral K x)

include h in
private theorem inverseCode_exists (x : R) (hx : x ≠ 0) :
    ∃ n : ℕ, x * (Encodable.decode (α := R) n).getD 0 = 1 := by
  obtain ⟨u, rfl⟩ := (h x).isUnit hx
  refine ⟨Encodable.encode u.inv, ?_⟩
  rw [Encodable.encodek]
  exact u.val_inv

variable [DecidableEq R]

private def inverseBySearch (x : R) : R :=
  if hx : x = 0 then 0
  else (Encodable.decode (α := R) (Nat.find (inverseCode_exists h x hx))).getD 0

private theorem inverseBySearch_zero : inverseBySearch h 0 = (0 : R) := by
  rw [inverseBySearch, dif_pos rfl]

private theorem mul_inverseBySearch (x : R) (hx : x ≠ 0) :
    x * inverseBySearch h x = 1 := by
  rw [inverseBySearch, dif_neg hx]
  exact Nat.find_spec (inverseCode_exists h x hx)

end

/-- Keep all the input ring operations. Integrality is used only to prove
termination of the search for a multiplicative inverse. -/
@[instance_reducible]
def makeField (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Encodable R] [DecidableEq R] (h : ∀ x : R, IsIntegral K x) : Field R where
  toCommRing := inferInstance
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  inv := inverseBySearch h
  inv_zero := inverseBySearch_zero h
  mul_inv_cancel := mul_inverseBySearch h
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

theorem makeField_toCommRing (K R : Type*) [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Encodable R] [DecidableEq R] (h : ∀ x : R, IsIntegral K x) :
    (makeField K R h).toCommRing = ‹CommRing R› := rfl

end Q476.Algo.Closure
