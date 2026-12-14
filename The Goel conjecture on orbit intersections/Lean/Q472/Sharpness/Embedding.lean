import Q472.Examples.Shear

/-!
The group-theoretic realization of the Skolem reduction. The infinite-order
hypothesis says that no nonzero integer kills the chosen point. All matrices
act by finite sums of integer multiples, even on groups containing torsion.
The geometric input is an infinite-order rational point and the realization
of these sums by morphisms on powers of the abelian variety.
-/

namespace Q472.Sharpness.Embedding

open Q472.Examples.Shear

variable {V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]

/-- Intertwining one step suffices for every nonnegative iterate. -/
theorem transfer_pow (e : V → W) (A : Module.End ℤ V) (B : Module.End ℤ W)
    (h : ∀ v, B (e v) = e (A v)) (v : V) (n : ℕ) :
    (B ^ n) (e v) = e ((A ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]

/-- The two time indices are independent. Neither map needs to be invertible. -/
theorem transfer_intersection (e : V → W) (he : Function.Injective e)
    (A C : Module.End ℤ V) (B D : Module.End ℤ W)
    (hA : ∀ v, B (e v) = e (A v)) (hC : ∀ v, D (e v) = e (C v)) (x y : V) :
    (∃ n m : ℕ, (B ^ n) (e x) = (D ^ m) (e y)) ↔
    ∃ n m : ℕ, (A ^ n) x = (C ^ m) y := by
  simp only [transfer_pow e A B hA, transfer_pow e C D hC, he.eq_iff]

variable {G : Type*} [AddCommGroup G] {ι κ τ : Type*}

/-- The same point is used in each coordinate of the lattice. -/
def multiples (P : G) : (ι → ℤ) →ₗ[ℤ] (ι → G) where
  toFun x i := x i • P
  map_add' x y := by
    funext i
    exact add_smul (x i) (y i) P
  map_smul' r x := by
    funext i
    change (r • x i) • P = r • (x i • P)
    rw [smul_eq_mul, mul_smul]

theorem multiples_injective (P : G) (hP : ∀ k : ℤ, k • P = 0 → k = 0) :
    Function.Injective (multiples (ι := ι) P) := by
  intro x y h
  funext i
  apply sub_eq_zero.mp
  apply hP
  rw [sub_smul]
  exact sub_eq_zero.mpr (congrFun h i)

/-- Integer matrices act on powers of any additive commutative group. -/
def action [Fintype κ] (A : Matrix ι κ ℤ) : (κ → G) →ₗ[ℤ] (ι → G) where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by
    funext i
    change (∑ j, A i j • (x j + y j)) = (∑ j, A i j • x j) + ∑ j, A i j • y j
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    change (∑ j, A i j • (r • x j)) = r • ∑ j, A i j • x j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm (A i j) r (x j))

theorem action_mul [Fintype κ] [Fintype τ]
    (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) (x : τ → G) :
    action (G := G) (A * B) x = action (G := G) A (action (G := G) B x) := by
  funext i
  change (∑ k, (A * B) i k • x k) = ∑ j, A i j • ∑ k, B j k • x k
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem action_multiples [Fintype κ] (P : G) (A : Matrix ι κ ℤ) (x : κ → ℤ) :
    action (G := G) A (multiples P x) = multiples P (action (G := ℤ) A x) := by
  funext i
  change (∑ j, A i j • (x j • P)) = (∑ j, A i j • x j) • P
  simp only [smul_eq_mul, Finset.sum_smul, mul_smul]

section Coordinates

variable [Fintype ι] [DecidableEq ι]

/-- Columns are images of the individual integer basis vectors. -/
def columns (A : Module.End ℤ (ι → ℤ)) : Matrix ι ι ℤ :=
  Matrix.of fun i j => A (fun k => if j = k then 1 else 0) i

theorem action_columns (A : Module.End ℤ (ι → ℤ)) (x : ι → ℤ) :
    action (G := ℤ) (columns A) x = A x := by
  have expand : (∑ j, x j • (fun k => if j = k then (1 : ℤ) else 0)) = x := by
    funext i
    simp [Finset.sum_apply, mul_ite]
  funext i
  calc
    _ = (∑ j, x j • A (fun k => if j = k then 1 else 0)) i := by
      change (∑ j, columns A i j • x j) = _
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      change A (fun k => if j = k then 1 else 0) i • x j =
        x j • A (fun k => if j = k then 1 else 0) i
      simp only [smul_eq_mul, mul_comm]
    _ = A (∑ j, x j • (fun k => if j = k then (1 : ℤ) else 0)) i := by
      rw [map_sum]
      simp only [map_smul]
    _ = A x i := by rw [expand]

/-- The representing matrix in any supplied integer coordinate system. -/
def representing (e : V ≃ₗ[ℤ] (ι → ℤ)) (A : Module.End ℤ V) : Matrix ι ι ℤ :=
  columns (e.toLinearMap.comp (A.comp e.symm.toLinearMap))

theorem action_representing (e : V ≃ₗ[ℤ] (ι → ℤ)) (P : G)
    (A : Module.End ℤ V) (v : V) :
    action (G := G) (representing e A) (multiples P (e v)) = multiples P (e (A v)) := by
  rw [action_multiples, representing, action_columns]
  simp

theorem intersection_representing (e : V ≃ₗ[ℤ] (ι → ℤ))
    (P : G) (hP : ∀ k : ℤ, k • P = 0 → k = 0)
    (A C : Module.End ℤ V) (x y : V) :
    (∃ n m : ℕ,
      ((action (G := G) (representing e A) : Module.End ℤ (ι → G)) ^ n)
        (multiples P (e x)) =
      ((action (G := G) (representing e C) : Module.End ℤ (ι → G)) ^ m)
        (multiples P (e y))) ↔
    ∃ n m : ℕ, (A ^ n) x = (C ^ m) y := by
  exact transfer_intersection (fun v => multiples P (e v))
    ((multiples_injective P hP).comp e.injective) A C
    (action (representing e A)) (action (representing e C))
    (action_representing e P A) (action_representing e P C) x y

end Coordinates

/-- The two extra coordinates are the doubling clock and the observation. -/
def pack : ((ι → ℤ) × ℤ × ℤ) ≃ₗ[ℤ] (Option (Option ι) → ℤ) where
  toFun p := fun
    | none => p.2.2
    | some none => p.2.1
    | some (some i) => p.1 i
  invFun x := ((fun i => x (some (some i))), x (some none), x none)
  left_inv _ := rfl
  right_inv x := by
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> rfl
  map_add' x y := by
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> rfl
  map_smul' r x := by
    funext j
    cases j with
    | none => rfl
    | some k => cases k <;> rfl

/-- Skolem for a finite-dimensional integer lattice reduces to two explicit
integer matrix actions on the group power with two additional coordinates. -/
theorem skolem_on_power [Fintype ι] [DecidableEq ι]
    (P : G) (hP : ∀ k : ℤ, k • P = 0 → k = 0)
    (A : Module.End ℤ (ι → ℤ)) (ℓ : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    (∃ n m : ℕ,
      ((action (G := G) (representing pack (clock A)) :
        Module.End ℤ (Option (Option ι) → G)) ^ n) (multiples P (pack (x, 1, 0))) =
      ((action (G := G) (representing pack (conjugate A ℓ)) :
        Module.End ℤ (Option (Option ι) → G)) ^ m)
          (multiples P (pack (shear ℓ (x, 1, 0))))) ↔
    ∃ n : ℕ, ℓ ((A ^ n) x) = 0 := by
  exact (intersection_representing pack P hP (clock A) (conjugate A ℓ)
    (x, 1, 0) (shear ℓ (x, 1, 0))).trans (intersection_iff_skolem A ℓ x)

end Q472.Sharpness.Embedding
