import Mathlib

namespace Q475

/-!
Laurent, *Équations exponentielles-polynômes et suites récurrentes linéaires*,
Astérisque 147–148 (1987), 123–124, Théorème 1(i),(ii).
These two propositions are external inputs. We use one equation and one block.
The lattice is written as a rectangular array with the maximum norm.
The polynomial coefficients in (ii) only need one integral linear form.
For a singleton index set the conclusions hold with representative zero.
-/

def LaurentConstant : Prop :=
  ∀ {I : Type} {s r : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → ℂ) (χ : I → (Fin s → Fin r → ℤ) → ℂ),
    (∀ a, χ a 0 = 1) → (∀ a b c, χ a (b + c) = χ a b * χ a c) →
    ∃ B : Finset (Fin s → Fin r → ℤ), ∀ x : Fin s → Fin r → ℤ,
    (∑ a ∈ S, p a * χ a x) = 0 →
    (∀ R : Finset I, R ⊂ S → R.Nonempty → (∑ a ∈ R, p a * χ a x) ≠ 0) →
    ∃ b ∈ B, ∀ v ∈ S, ∀ w ∈ S, χ v (x - b) = χ w (x - b)

def LaurentLog : Prop :=
  ∀ {I : Type} {s r : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → Polynomial ℂ) (d : (Fin s → Fin r → ℤ) →ₗ[ℤ] ℤ)
      (χ : I → (Fin s → Fin r → ℤ) → ℂ),
    (∀ a, χ a 0 = 1) → (∀ a b c, χ a (b + c) = χ a b * χ a c) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin s → Fin r → ℤ,
    (∑ a ∈ S, (p a).eval (d x : ℂ) * χ a x) = 0 →
    (∀ R : Finset I, R ⊂ S → R.Nonempty →
      (∑ a ∈ R, (p a).eval (d x : ℂ) * χ a x) ≠ 0) →
    ∃ b : Fin s → Fin r → ℤ, ‖b‖ ≤ C * Real.log (2 + ‖x‖) ∧
      ∀ v ∈ S, ∀ w ∈ S, χ v (x - b) = χ w (x - b)

variable {r : ℕ}

noncomputable def laurentCharacter (α : Fin r → ℂ) (z : Fin r → ℤ) : ℂ :=
  ∏ t, α t ^ z t

theorem laurentCharacter_zero (α : Fin r → ℂ) : laurentCharacter α 0 = 1 := by
  simp [laurentCharacter]

theorem laurentCharacter_add (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x y : Fin r → ℤ) :
    laurentCharacter α (x + y) = laurentCharacter α x * laurentCharacter α y := by
  simp only [laurentCharacter, Pi.add_apply, zpow_add₀ (hα _), Finset.prod_mul_distrib]

theorem laurentCharacter_sub (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x y : Fin r → ℤ) :
    laurentCharacter α (x - y) = laurentCharacter α x / laurentCharacter α y := by
  simp only [laurentCharacter, Pi.sub_apply, zpow_sub₀ (hα _), Finset.prod_div_distrib]

theorem laurentCharacter_ne_zero (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x : Fin r → ℤ) : laurentCharacter α x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (hα t)

theorem laurentCharacter_injective (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) :
    Function.Injective (laurentCharacter α) := by
  intro x y h
  have hrel : laurentCharacter α (x - y) = 1 := by
    rw [laurentCharacter_sub α hα, h, div_self (laurentCharacter_ne_zero α hα y)]
  exact sub_eq_zero.mp (funext (hi (x - y) hrel))

end Q475
