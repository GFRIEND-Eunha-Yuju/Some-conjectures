import Q472.Presentation.Modulus

/-!
# Q472, §5. Descending an affine map through a lattice projection

The projection is idempotent and its kernel consists of the vectors whose
images under the presentation map are killed by the modulus. The projected
iterate therefore evolves autonomously. A finite residue vector determines
the residual group element, which recovers exact equality of the two points.
-/

namespace Q472.Presentation.Descent

variable {s : ℕ} {G : Type*} [AddCommGroup G]

/-- The part omitted by the projection has image killed by the modulus. -/
theorem residual_killed (D : ℕ) (f : (Fin s → ℤ) →+ G)
    (π : (Fin s → ℤ) →+ (Fin s → ℤ))
    (hp : ∀ x, π x = 0 ↔ D • f x = 0) (hid : ∀ x, π (π x) = π x)
    (x : Fin s → ℤ) :
    D • f (x - π x) = 0 := by
  apply (hp _).mp
  rw [map_sub, hid, sub_self]

/-- A lifted affine step needs only the projected input to compute its
projected output. -/
theorem affine_step (D : ℕ) (_hD : 0 < D) (f : (Fin s → ℤ) →+ G)
    (π : (Fin s → ℤ) →+ (Fin s → ℤ))
    (hp : ∀ x, π x = 0 ↔ D • f x = 0) (hid : ∀ x, π (π x) = π x)
    (A : (Fin s → ℤ) →+ (Fin s → ℤ)) (φ : G →+ G)
    (hA : ∀ x, f (A x) = φ (f x)) (b x : Fin s → ℤ) :
    π (A x + b) = π (A (π x)) + π b := by
  have heq : π (A x) = π (A (π x)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, hp, hA, ← map_nsmul,
      residual_killed D f π hp hid x, map_zero]
  rw [map_add, heq]

/-- The label of a residue vector is the image of the residual part of its
standard representative. -/
def label {D : ℕ} (f : (Fin s → ℤ) →+ G)
    (π : (Fin s → ℤ) →+ (Fin s → ℤ)) (a : Fin s → Fin D) : G :=
  f (Modulus.rep a - π (Modulus.rep a))

theorem label_reduce (D : ℕ) (hD : 0 < D) (f : (Fin s → ℤ) →+ G)
    (π : (Fin s → ℤ) →+ (Fin s → ℤ))
    (hp : ∀ x, π x = 0 ↔ D • f x = 0) (hid : ∀ x, π (π x) = π x)
    (x : Fin s → ℤ) :
    label f π (Modulus.reduce D hD x) = f (x - π x) := by
  have residual_add (u z : Fin s → ℤ) :
      f ((u + D • z) - π (u + D • z)) = f (u - π u) := by
    rw [map_add, map_nsmul, add_sub_add_comm, ← smul_sub, map_add,
      map_nsmul, residual_killed D f π hp hid z, add_zero]
  obtain ⟨z, hz⟩ := Modulus.decompose D hD x
  exact (residual_add (Modulus.rep (Modulus.reduce D hD x)) z).symm.trans
    (congrArg (fun t => f (t - π t)) hz.symm)

/-- Exact equality in the presented group amounts to equality of the free
projections and equality of the labels of the residue vectors. -/
theorem labelled_eq_iff (D : ℕ) (hD : 0 < D) (f : (Fin s → ℤ) →+ G)
    (π : (Fin s → ℤ) →+ (Fin s → ℤ))
    (hp : ∀ x, π x = 0 ↔ D • f x = 0) (hid : ∀ x, π (π x) = π x)
    (x y : Fin s → ℤ) :
    f x = f y ↔ π x = π y ∧
      label f π (Modulus.reduce D hD x) = label f π (Modulus.reduce D hD y) := by
  rw [label_reduce D hD f π hp hid x, label_reduce D hD f π hp hid y,
    map_sub, map_sub]
  constructor
  · intro hxy
    have heq : π x = π y := by
      apply sub_eq_zero.mp
      rw [← map_sub, hp, map_sub, hxy, sub_self, smul_zero]
    exact ⟨heq, by rw [hxy, heq]⟩
  · rintro ⟨heq, hres⟩
    rw [heq] at hres
    simpa only [sub_add_cancel] using congrArg (fun t : G => t + f (π y)) hres

end Q472.Presentation.Descent
