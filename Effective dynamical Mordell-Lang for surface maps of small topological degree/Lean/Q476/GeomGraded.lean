import Mathlib
import Q476.GeomLocal

/-!
# Q476, §2. Multigraded spaces of polynomial values

For each point we fix representatives of all its projective coordinates.
The image of evaluation automatically identifies any two polynomials
whose values agree everywhere on the given point set.
-/

namespace Q476.GeomGraded

open scoped Pointwise

/-- The polynomial space with separate degrees in all blocks. -/
noncomputable def polynomials (K : Type*) [Field K] {I : Type*}
    (D : I → Type*) (J : Type*) [∀ i, Fintype (D i)] [Fintype J]
    (d : I → ℕ) (m : ℕ) : Submodule K (MvPolynomial (Sigma D ⊕ J) K) :=
  MvPolynomial.restrictSupport K
    {e | (∀ i, (∑ a, e (Sum.inl ⟨i, a⟩)) = d i) ∧ (∑ j, e (Sum.inr j)) = m}

variable {K X I J : Type*} [Field K] {D : I → Type*}
  [∀ i, Fintype (D i)] [Fintype J]

/-- The last degree varies independently of the degrees of the other blocks. -/
def HasDegrees (p : MvPolynomial (Sigma D ⊕ J) K) (d : I → ℕ) (m : ℕ) : Prop :=
  ∀ e ∈ p.support, (∀ i, (∑ a, e (Sum.inl ⟨i, a⟩)) = d i) ∧
    (∑ j, e (Sum.inr j)) = m

theorem mem_polynomials_iff {p : MvPolynomial (Sigma D ⊕ J) K}
    {d : I → ℕ} {m : ℕ} :
    p ∈ polynomials K D J d m ↔ HasDegrees p d m := by
  rw [polynomials, MvPolynomial.mem_restrictSupport_iff]
  exact ⟨fun h e he => h he, fun h e he => h e he⟩

theorem hasDegrees_scaled_iff {p : MvPolynomial (Sigma D ⊕ J) K}
    {c : I → ℕ} {m : ℕ} :
    HasDegrees p (fun i => m * c i) m ↔ GeomLocal.HasDegrees p m c :=
  Iff.rfl

/-- Cancellations in the product can only remove exponents from the sum
of the two supports. -/
theorem HasDegrees.mul {p r : MvPolynomial (Sigma D ⊕ J) K}
    {d b : I → ℕ} {m n : ℕ} (hp : HasDegrees p d m) (hr : HasDegrees r b n) :
    HasDegrees (p * r) (d + b) (m + n) := by
  classical
  intro e he
  obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p r he)
  constructor
  · intro i
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, (hp a ha).1 i,
      (hr t ht).1 i, Pi.add_apply]
  · simp only [Finsupp.add_apply, Finset.sum_add_distrib, (hp a ha).2, (hr t ht).2]

/-- Pure powers also include the constant polynomial at exponent zero. -/
theorem y_pow_degrees (j : J) (q : ℕ) :
    HasDegrees ((MvPolynomial.X (Sum.inr j) : MvPolynomial (Sigma D ⊕ J) K) ^ q)
      (0 : I → ℕ) q := by
  classical
  intro e he
  rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at he
  subst e
  simp [Finsupp.single_apply]

/-- Simultaneous evaluation at every point is linear in the polynomial. -/
noncomputable def evaluation (x : X → ∀ i, D i → K) (y : X → J → K) :
    MvPolynomial (Sigma D ⊕ J) K →ₗ[K] (X → K) where
  toFun p z := MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) p
  map_add' p r := by
    funext z
    exact map_add (MvPolynomial.eval (GeomLocal.coordinates (x z) (y z))) p r
  map_smul' a p := by
    funext z
    exact MvPolynomial.smul_eval (GeomLocal.coordinates (x z) (y z)) p a

/-- Multigraded coordinate functions on the point set. -/
noncomputable def values (x : X → ∀ i, D i → K) (y : X → J → K)
    (d : I → ℕ) (m : ℕ) : Submodule K (X → K) :=
  (polynomials K D J d m).map (evaluation x y)

theorem mem_values_iff {x : X → ∀ i, D i → K} {y : X → J → K}
    {d : I → ℕ} {m : ℕ} {v : X → K} :
    v ∈ values x y d m ↔ ∃ p : MvPolynomial (Sigma D ⊕ J) K,
      HasDegrees p d m ∧
      ∀ z, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) p = v z := by
  rw [values, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, heval⟩
    exact ⟨p, mem_polynomials_iff.mp hp, fun z => congrFun heval z⟩
  · rintro ⟨p, hp, heval⟩
    exact ⟨p, mem_polynomials_iff.mpr hp, funext heval⟩

/-- Membership gives an actual polynomial with the exact support condition
needed by the local height estimates. -/
theorem mem_values_scaled_iff {x : X → ∀ i, D i → K} {y : X → J → K}
    {c : I → ℕ} {m : ℕ} {v : X → K} :
    v ∈ values x y (fun i => m * c i) m ↔
      ∃ p : MvPolynomial (Sigma D ⊕ J) K, GeomLocal.HasDegrees p m c ∧
        ∀ z, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) p = v z :=
  mem_values_iff

/-- Pointwise multiplication adds the multidegrees of the representatives. -/
theorem mul_mem_values {x : X → ∀ i, D i → K} {y : X → J → K}
    {d b : I → ℕ} {m n : ℕ} {v w : X → K}
    (hv : v ∈ values x y d m) (hw : w ∈ values x y b n) :
    (fun z => v z * w z) ∈ values x y (d + b) (m + n) := by
  obtain ⟨p, hp, ep⟩ := mem_values_iff.mp hv
  obtain ⟨r, hr, er⟩ := mem_values_iff.mp hw
  refine mem_values_iff.mpr ⟨p * r, hp.mul hr, fun z => ?_⟩
  rw [map_mul, ep z, er z]

theorem y_pow_mem (x : X → ∀ i, D i → K) (y : X → J → K) (j : J) (q : ℕ) :
    (fun z => y z j ^ q) ∈ values x y 0 q := by
  refine mem_values_iff.mpr ⟨MvPolynomial.X (Sum.inr j) ^ q, y_pow_degrees j q, fun z => ?_⟩
  simp [GeomLocal.coordinates]

/-- Multiplication by a distinguished coordinate power only raises the last degree. -/
theorem mul_y_pow_mem (x : X → ∀ i, D i → K) (y : X → J → K)
    (d : I → ℕ) (m q : ℕ) (j : J) {v : X → K} (hv : v ∈ values x y d m) :
    (fun z => v z * y z j ^ q) ∈ values x y d (m + q) := by
  simpa only [add_zero] using mul_mem_values hv (y_pow_mem x y j q)

end Q476.GeomGraded
