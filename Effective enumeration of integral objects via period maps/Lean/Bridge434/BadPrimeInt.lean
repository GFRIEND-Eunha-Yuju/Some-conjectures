import HermiteCommon
import Mathlib

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

theorem bad_int_norm (p : Nat.Primes) (x : Qpbar p) (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  have hi : IsIntegral (integers (Qpbar p)) x := hx.tower_top
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff (Qpbar p)).mp
    (inferInstance : IsIntegrallyClosed (integers (Qpbar p))) hi
  exact y.property

#print axioms bad_int_norm

end Q478.External
