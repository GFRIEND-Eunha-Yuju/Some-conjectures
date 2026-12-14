import Mathlib

/-!
# Q472. Certifying the saturation of a list of point relations

The map `f` evaluates combinations of the given points. The columns of `β`
are verified relations, and the columns of `ι` evaluate to independent
points. Joint spanning over the rationals is witnessed by one equation
with a positive denominator per standard basis vector. The results below
apply to any such witnesses, independently of how they were found.
-/

namespace Q472.Presentation.Saturation

variable {s t r : ℕ} {G : Type*} [AddCommGroup G]

def basisVector {d : ℕ} (i : Fin d) : Fin d → ℤ :=
  fun j => if i = j then 1 else 0

theorem basis_expansion {d : ℕ} (x : Fin d → ℤ) :
    (∑ i, x i • basisVector i) = x := by
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, basisVector, zsmul_eq_mul, mul_ite]

/-- Testing the images of the relation columns suffices. -/
theorem relations_of_basis (f : (Fin s → ℤ) →+ G)
    (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (h : ∀ i, f (β (basisVector i)) = 0) (z : Fin t → ℤ) :
    f (β z) = 0 := by
  rw [← basis_expansion z, map_sum, map_sum]
  simp only [map_zsmul, h, smul_zero, Finset.sum_const_zero]

/-- The denominators can vary among the basis vectors. -/
theorem span_of_basis (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (h : ∀ i : Fin s, ∃ n : ℕ, 0 < n ∧ ∃ y z, n • basisVector i = ι y + β z)
    (x : Fin s → ℤ) : ∃ n : ℕ, 0 < n ∧ ∃ y z, n • x = ι y + β z := by
  have hsum (u : Finset (Fin s)) :
      ∃ n : ℕ, 0 < n ∧ ∃ y z, n • (∑ i ∈ u, x i • basisVector i) = ι y + β z := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1, Nat.zero_lt_one, 0, 0, by simp⟩
    | @insert i u hi ih =>
      obtain ⟨a, ha, y, z, he⟩ := h i
      obtain ⟨b, hb, v, w, hs⟩ := ih
      refine ⟨a * b, Nat.mul_pos ha hb, b • (x i • y) + a • v,
        b • (x i • z) + a • w, ?_⟩
      have hterm : (a * b) • (x i • basisVector i) =
          b • (x i • (ι y + β z)) := by
        rw [Nat.mul_comm a b, mul_smul, smul_comm a (x i), he]
      rw [Finset.sum_insert hi, smul_add, hterm, mul_smul, hs]
      simp only [smul_add, map_add, map_nsmul, map_zsmul]
      abel
  simpa only [basis_expansion] using hsum Finset.univ

/-- The inverse image of the torsion subgroup is precisely the saturation
of the known relations. Independence is required only on the point side. -/
theorem torsion_iff (f : (Fin s → ℤ) →+ G)
    (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (hβ : ∀ z, f (β z) = 0) (hι : Function.Injective (f.comp ι))
    (hspan : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ y z, n • x = ι y + β z)
    (x : Fin s → ℤ) :
    (∃ a : ℕ, 0 < a ∧ a • f x = 0) ↔ ∃ m : ℕ, 0 < m ∧ ∃ z, m • x = β z := by
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨n, hn, y, z, he⟩ := hspan x
    have hy : n • f x = f (ι y) := by
      rw [← map_nsmul, he, map_add, hβ, add_zero]
    have hzero : a • y = 0 := by
      apply hι
      change f (ι (a • y)) = f (ι 0)
      rw [map_nsmul, map_nsmul, ← hy, smul_comm a n, hx, smul_zero, map_zero, map_zero]
    refine ⟨a * n, Nat.mul_pos ha hn, a • z, ?_⟩
    rw [mul_smul, he, smul_add, ← map_nsmul, hzero, map_zero, zero_add, map_nsmul]
  · rintro ⟨m, hm, z, he⟩
    exact ⟨m, hm, by rw [← map_nsmul, he, hβ]⟩

theorem kernel_in_saturation (f : (Fin s → ℤ) →+ G)
    (β : (Fin t → ℤ) →+ (Fin s → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (hβ : ∀ z, f (β z) = 0) (hι : Function.Injective (f.comp ι))
    (hspan : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ y z, n • x = ι y + β z)
    (x : Fin s → ℤ) (hx : f x = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ z, m • x = β z :=
  (torsion_iff f β ι hβ hι hspan x).mp ⟨1, Nat.zero_lt_one, by simpa using hx⟩

end Q472.Presentation.Saturation
