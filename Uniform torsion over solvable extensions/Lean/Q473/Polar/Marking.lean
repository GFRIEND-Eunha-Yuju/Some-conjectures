import Q473.Polar.Level
import Q473.Polar.Descent

namespace Q473.Polar

section Level

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Division by the denominator on the level group preserves equivariance. -/
theorem polar_level_equivariance (σ T : G ≃+ G) (U : G →+ G) (r : ℤ)
    (hT : ∀ x, T x = r • U x) (hU : ∀ x, σ (U x) = U (σ x)) (x : G) :
    σ (T x) = T (σ x) := by
  rw [hT, hT, map_zsmul, hU]

/-- Marked isomorphisms induce the specified map on the whole level group. -/
theorem polar_marked_level_action (Tp Tq : G ≃+ G) (α : H ≃+ G) (F : G → G)
    (hmark : ∀ z, F (Tp.symm (α z)) = Tq.symm (α z)) (x : G) :
    F x = Tq.symm (Tp x) := by
  simpa using hmark (α.symm (Tp x))

/-- The marking need not itself be Galois invariant. Both changes of marking
commute with the Galois action, so their ratio does as well. -/
theorem polar_marked_equivariance (σ Tp Tq : G ≃+ G) (α : H ≃+ G) (F : G → G)
    (hmark : ∀ z, F (Tp.symm (α z)) = Tq.symm (α z))
    (hp : ∀ x, σ (Tp x) = Tp (σ x)) (hq : ∀ x, σ (Tq x) = Tq (σ x)) (x : G) :
    σ (F x) = F (σ x) := by
  have h (y : G) : Tq (F y) = Tp y := by
    rw [polar_marked_level_action Tp Tq α F hmark, AddEquiv.apply_symm_apply]
  apply Tq.injective
  rw [← hq, h, hp, h]

end Level

section Lattice

variable {L M G : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup G]

/-- Two isomorphisms with the same pullback of a positive integral quadratic
form coincide if their reductions agree at a positive power of three. -/
theorem polar_isometry_of_level_eq {u : ℕ} (hu : 0 < u)
    (reduce : M →+ G) (hker : ∀ y, reduce y = 0 → ∃ z, y = (3 : ℕ) ^ u • z)
    (q : M → ℕ) (hzero : ∀ x, q x = 0 ↔ x = 0)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (f g : L ≃+ M) (hiso : ∀ x, q (g x) = q (f x))
    (heq : ∀ x, reduce (g x) = reduce (f x)) : g = f := by
  let U : M →+ M := (f.symm.trans g).toAddMonoidHom
  have hU (x : M) : q (U x) = q x := by
    change q (g (f.symm x)) = q x
    rw [hiso, AddEquiv.apply_symm_apply]
  have hlevel (x : M) : ∃ y, U x - x = (3 : ℕ) • y := by
    have hz : reduce (U x - x) = 0 := by
      rw [map_sub]
      change reduce (g (f.symm x)) - reduce x = 0
      rw [heq, AddEquiv.apply_symm_apply, sub_self]
    obtain ⟨z, hz'⟩ := hker _ hz
    refine ⟨(3 : ℕ) ^ (u - 1) • z, ?_⟩
    rw [hz', ← mul_smul, ← pow_succ', Nat.sub_add_cancel hu]
  apply AddEquiv.ext
  intro x
  have h := level_three_rigidity q hzero hpar U hU hlevel (f x)
  change g (f.symm (f x)) = f x at h
  rwa [AddEquiv.symm_apply_apply] at h

/-- For each Galois element σ, compare f with its conjugate on integral
lattices. The two reduction identities are the compatibility of the action
on homology with the one on torsion, including Galois conjugation. -/
theorem polar_marked_descent {H : Type*} [AddCommGroup H] {u : ℕ} (hu : 0 < u)
    (σ Tp Tq : G ≃+ G) (α : H ≃+ G) (F : G → G)
    (hmark : ∀ z, F (Tp.symm (α z)) = Tq.symm (α z))
    (hp : ∀ x, σ (Tp x) = Tp (σ x)) (hq : ∀ x, σ (Tq x) = Tq (σ x))
    (source : L →+ G) (target : M →+ G)
    (hker : ∀ y, target y = 0 → ∃ z, y = (3 : ℕ) ^ u • z)
    (q : M → ℕ) (hzero : ∀ x, q x = 0 ↔ x = 0)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (f conjugate : L ≃+ M) (hiso : ∀ x, q (conjugate x) = q (f x))
    (hf : ∀ x, target (f x) = F (source x))
    (hconj : ∀ x, target (conjugate x) = σ (F (σ.symm (source x)))) :
    conjugate = f := by
  refine polar_isometry_of_level_eq hu target hker q hzero hpar f conjugate hiso ?_
  intro x
  rw [hconj, hf, polar_marked_equivariance σ Tp Tq α F hmark hp hq,
    AddEquiv.apply_symm_apply]

end Lattice

end Q473.Polar
