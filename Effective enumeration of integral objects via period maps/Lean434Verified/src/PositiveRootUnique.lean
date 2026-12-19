import OAI.NumberTheory.Transcendence.Arith.Local.Adic

namespace Q478.External

open Polynomial

theorem positive_root_unique {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (P : Polynomial R) (h : IsCoprime P (derivative P)) (x y : R)
    (hx : P.eval x = 0) (hy : P.eval y = 0)
    (he : IsLocalRing.residue R x = IsLocalRing.residue R y) : x = y := by
  apply OAI.NumberTheory.Transcendence.Arith.Local.eq_of_simple hx hy he
  obtain ⟨a, b, hab⟩ := h
  have hb : b.eval x * (derivative P).eval x = 1 := by
    simpa only [eval_add, eval_mul, hx, mul_zero, zero_add, eval_one] using
      congrArg (Polynomial.eval x) hab
  exact ⟨⟨_, b.eval x, (mul_comm _ _).trans hb, hb⟩, rfl⟩

end Q478.External
