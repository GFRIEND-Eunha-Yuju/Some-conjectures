import Mathlib
import Q476.GeomCurveZeros
import Q476.GeomGraded
import Q476.GeomFiniteDim

/-!
# Q476. Separation on the product of two projective spaces

At two distinct points, a nonzero two-by-two minor in either projective
factor produces a linear form separating them. Nonvanishing coordinates
in the other blocks supply the remaining degrees.
-/

namespace Q476.GeomCurveSeparation

open GeomGraded

variable {K Z I J : Type*} [Field K]

theorem linear_separator (U : Submodule K (Z → K)) (x : Z → I → K)
    (coords : ∀ i, (fun z => x z i) ∈ U) {z w : Z}
    (different : ∃ i j, x z i * x w j ≠ x z j * x w i) :
    ∃ f ∈ U, f z ≠ 0 ∧ f w = 0 := by
  obtain ⟨i, j, h⟩ := different
  refine ⟨x w j • (fun u => x u i) - x w i • (fun u => x u j),
    U.sub_mem (U.smul_mem _ (coords i)) (U.smul_mem _ (coords j)), ?_, ?_⟩
  · change x w j * x z i - x w i * x z j ≠ 0
    rw [mul_comm (x w j), mul_comm (x w i)]
    exact sub_ne_zero.mpr h
  · change x w j * x w i - x w i * x w j = 0
    exact sub_eq_zero.mpr (mul_comm _ _)

variable [Fintype I] [Fintype J]

noncomputable abbrev space (x : Z → Fin 1 → I → K) (y : Z → J → K) (d e : ℕ) :=
  values (D := fun _ : Fin 1 => I) x y (fun _ => d) e

theorem product {x : Z → Fin 1 → I → K} {y : Z → J → K}
    {d e a b : ℕ} {f g : Z → K} (hf : f ∈ space x y d e) (hg : g ∈ space x y a b) :
    f * g ∈ space x y (d + a) (e + b) :=
  mul_mem_values (D := fun _ : Fin 1 => I) hf hg

theorem first_power (x : Z → Fin 1 → I → K) (y : Z → J → K) (i : I) (m : ℕ) :
    (fun z => x z 0 i ^ m) ∈ space x y m 0 := by
  classical
  apply mem_values_iff.mpr
  refine ⟨MvPolynomial.X (Sum.inl ⟨0, i⟩) ^ m, ?_, ?_⟩
  · intro e he
    rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at he
    subst e
    constructor
    · intro a
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      simp [Finsupp.single_apply]
    · simp
  · intro z
    simp [GeomLocal.coordinates]

variable (x : Z → Fin 1 → I → K) (y : Z → J → K)
    (hx : ∀ z, x z 0 ≠ 0) (hy : ∀ z, y z ≠ 0)
    (distinct : ∀ z w : Z, w ≠ z →
      (∃ i j, x z 0 i * x w 0 j ≠ x z 0 j * x w 0 i) ∨
      (∃ i j, y z i * y w j ≠ y z j * y w i))

include hx hy distinct in
theorem separate {B : ℕ} (positive : 0 < B) (z w : Z) :
    ∃ f ∈ space x y B 1, f z ≠ 0 ∧ (w ≠ z → f w = 0) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hx z)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hy z)
  change x z 0 i ≠ 0 at hi
  change y z j ≠ 0 at hj
  have left (a : I) : (fun u => x u 0 a) ∈ space x y 1 0 := by
    simpa only [pow_one] using first_power x y a 1
  have right (a : J) : (fun u => y u a) ∈ space x y 0 1 := by
    have h := y_pow_mem (D := fun _ : Fin 1 => I) x y a 1
    rw [show (0 : Fin 1 → ℕ) = (fun _ => 0) by funext i; rfl] at h
    simp only [pow_one] at h
    exact h
  have combine (f g : Z → K) (hf : f ∈ space x y 1 0) (hg : g ∈ space x y 0 1)
      (fnz : f z ≠ 0) (gnz : g z ≠ 0) (kill : w ≠ z → f w = 0 ∨ g w = 0) :
      ∃ h ∈ space x y B 1, h z ≠ 0 ∧ (w ≠ z → h w = 0) := by
    have hm := product (product hf hg) (first_power x y i (B - 1))
    rw [show 1 + 0 + (B - 1) = B by omega] at hm
    refine ⟨_, hm, mul_ne_zero (mul_ne_zero fnz gnz) (pow_ne_zero _ hi), ?_⟩
    intro hw
    change f w * g w * x w 0 i ^ (B - 1) = 0
    rw [mul_eq_zero.mpr (kill hw), zero_mul]
  by_cases same : w = z
  · exact combine _ _ (left i) (right j) hi hj (fun h => (h same).elim)
  rcases distinct z w same with h | h
  · obtain ⟨f, hf, hn, hw⟩ :=
      linear_separator (space x y 1 0) (fun u => x u 0) left h
    exact combine f _ hf (right j) hn hj (fun _ => Or.inl hw)
  · obtain ⟨g, hg, hn, hw⟩ := linear_separator (space x y 0 1) y right h
    exact combine _ g (left i) hg hi hn (fun _ => Or.inr hw)

include hx hy distinct in
/-- A nonzero coordinate of the polynomial vector has only finitely many
zeros on the curve. The Hilbert input uses only the (B,1) direction. -/
theorem finite_polynomial_zeros [TopologicalSpace Z] {B D r : ℕ} (positive : 0 < B)
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ n, ∀ p : MvPolynomial (Sigma (fun _ : Fin 1 => I) ⊕ J) K,
      HasDegrees (D := fun _ : Fin 1 => I) p (fun _ => n * B) n →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => I) (x z) (y z)) p = 0})
    (c : ℝ) (hilbert : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (space x y (n * B) n) : ℝ) = (D : ℝ) * n + c)
    (p : MvPolynomial (Sigma (fun _ : Fin 1 => I) ⊕ J) K)
    (hp : HasDegrees (D := fun _ : Fin 1 => I) p (fun _ => r * B) r)
    (hn : ∃ z, MvPolynomial.eval
      (GeomLocal.coordinates (D := fun _ : Fin 1 => I) (x z) (y z)) p ≠ 0) :
    {z | MvPolynomial.eval
      (GeomLocal.coordinates (D := fun _ : Fin 1 => I) (x z) (y z)) p = 0}.Finite := by
  refine GeomCurveZeros.finite_zero_set (fun n => space x y (n * B) n)
    ?_ ?_ irreducible ?_ (r := r) ?_ hn c hilbert
  · intro n m f g hf hg
    rw [Nat.add_mul]
    exact product hf hg
  · simpa only [one_mul] using separate x y hx hy distinct positive
  · intro n f hf
    obtain ⟨q, hq, eq⟩ := mem_values_iff.mp hf
    simpa only [eq] using closed n q hq
  · exact mem_values_iff.mpr ⟨p, hp, fun _ => rfl⟩

end Q476.GeomCurveSeparation
