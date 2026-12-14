import Mathlib

/-!
# Q472, §5. A finite certificate for independence in the rational point group

The map `f` takes integer coefficients to the corresponding combination of points.
The geometric input is a test for rational preimages under multiplication by `p`,
including the check that the fiber of zero has only the origin. This file proves
soundness of the certificate. The existence of a suitable prime for independent
points uses finite generation separately.
-/

namespace Q472.Geometry.ModP

variable {G : Type*} [AddCommGroup G] {r p : ℕ}

/-- Each relation can be divided by the modulus inside the kernel. -/
theorem divide_relation (f : (Fin r → ℤ) →+ G) (hp : 2 ≤ p)
    (hfree : ∀ b : G, (p : ℤ) • b = 0 → b = 0)
    (htest : ∀ a : Fin r → Fin p,
      (∃ b : G, (p : ℤ) • b = f (fun i => ((a i).val : ℤ))) →
      ∀ i, (a i).val = 0)
    (x : Fin r → ℤ) (hx : f x = 0) :
    ∃ y : Fin r → ℤ, x = (p : ℤ) • y ∧ f y = 0 := by
  have hpos : 0 < (p : ℤ) := by omega
  let a : Fin r → Fin p := fun i => ⟨(x i % (p : ℤ)).toNat, by
    have hlt := Int.emod_lt_of_pos (x i) hpos
    omega⟩
  let y : Fin r → ℤ := fun i => x i / (p : ℤ)
  have hres (i : Fin r) : ((a i).val : ℤ) = x i % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (x i) hpos.ne')
  have hsplit : x = (fun i => ((a i).val : ℤ)) + (p : ℤ) • y := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, hres]
    exact (Int.emod_add_mul_ediv (x i) (p : ℤ)).symm
  rw [hsplit, map_add, map_zsmul] at hx
  have ha : ∀ i, (a i).val = 0 := by
    apply htest a
    refine ⟨-f y, ?_⟩
    rw [smul_neg]
    have heq := congrArg (fun z : G => z + -((p : ℤ) • f y)) hx
    simpa only [add_assoc, add_neg_cancel, add_zero, zero_add] using heq.symm
  have hzero : (fun i => ((a i).val : ℤ)) = (0 : Fin r → ℤ) := by
    funext i
    simp [ha i]
  rw [hzero, zero_add] at hsplit
  rw [hzero, map_zero, zero_add] at hx
  exact ⟨y, hsplit, hfree _ hx⟩

/-- Coordinatewise infinite descent for any kernel closed under division by `p`. -/
theorem injective_of_kernel_descent (f : (Fin r → ℤ) →+ G) (hp : 2 ≤ p)
    (hdiv : ∀ x : Fin r → ℤ, f x = 0 →
      ∃ y : Fin r → ℤ, x = (p : ℤ) • y ∧ f y = 0) :
    Function.Injective f := by
  have descent (i : Fin r) (n : ℕ) :
      ∀ x : Fin r → ℤ, f x = 0 → (x i).natAbs ≤ n → x i = 0 := by
    induction n with
    | zero =>
      intro x _ hbound
      omega
    | succ n ih =>
      intro x hx hbound
      obtain ⟨y, hxy, hy⟩ := hdiv x hx
      have hi : x i = (p : ℤ) * y i := by
        simpa [Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul] using congrFun hxy i
      rw [hi, Int.natAbs_mul, Int.natAbs_natCast] at hbound
      have htwice := Nat.mul_le_mul_right (y i).natAbs hp
      have hyi : y i = 0 := ih y hy (by omega)
      rw [hi, hyi, mul_zero]
  intro x y hxy
  apply sub_eq_zero.mp
  have hker : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  funext i
  exact descent i ((x - y) i).natAbs (x - y) hker le_rfl

/-- If no nonzero residue vector maps into `pG` and `G` has no nonzero
`p`-torsion, then the given points are integrally independent. -/
theorem injective_of_residue_test (f : (Fin r → ℤ) →+ G) (hp : 2 ≤ p)
    (hfree : ∀ b : G, (p : ℤ) • b = 0 → b = 0)
    (htest : ∀ a : Fin r → Fin p,
      (∃ b : G, (p : ℤ) • b = f (fun i => ((a i).val : ℤ))) →
      ∀ i, (a i).val = 0) :
    Function.Injective f :=
  injective_of_kernel_descent f hp (divide_relation f hp hfree htest)

end Q472.Geometry.ModP
