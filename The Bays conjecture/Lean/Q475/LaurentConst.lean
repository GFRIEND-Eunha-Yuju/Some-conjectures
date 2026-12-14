import Mathlib
import Q475.LaurentBase
import Q475.LaurentRows

namespace Q475

/-- Ratios on a fixed minimal support take only finitely many values.
The fixed factors are absorbed into the coefficients before applying Laurent. -/
theorem laurent_constant_values (H : LaurentConstant) {n r : ℕ}
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (ζ : (Fin n → ℤ) → ℂ) (p : (Fin n → ℤ) → ℂ)
    (S : Finset (Fin n → ℤ)) (hS : S.Nonempty)
    (v w : Fin n → ℤ) (hv : v ∈ S) (hw : w ∈ S) :
    ∃ B : Finset ℂ, ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ),
      (∑ a ∈ S, p a * (ζ a * ∏ t, α t ^ (m a t))) = 0 →
      (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
        (∑ a ∈ R, p a * (ζ a * ∏ t, α t ^ (m a t))) ≠ 0) →
      ζ (v - w) * ∏ t, α t ^ (m (v - w) t) ∈ B := by
  classical
  obtain ⟨f, _, hf, _, _⟩ := laurent_rows (r := r) ⊤ (Pi.basisFun ℤ (Fin n))
    (Pi.basisFun ℤ (Fin n)).span_eq.symm
  let χ (a : Fin n → ℤ) (x : Fin n → Fin r → ℤ) := laurentCharacter α (f a x)
  have hzero : ∀ a, χ a 0 = 1 := by
    intro a
    simp only [χ, map_zero, laurentCharacter_zero]
  have hadd : ∀ a x y, χ a (x + y) = χ a x * χ a y := by
    intro a x y
    simp only [χ, map_add, laurentCharacter_add α hα]
  obtain ⟨B, hB⟩ := H S hS (fun a => p a * ζ a) χ hzero hadd
  refine ⟨B.image (fun b => ζ (v - w) * (χ v b / χ w b)), ?_⟩
  intro m hsum hmin
  let x := fun k => m (Pi.basisFun ℤ (Fin n) k)
  have hx (a : Fin n → ℤ) : χ a x = laurentCharacter α (m a) :=
    congrArg (laurentCharacter α) (hf a Submodule.mem_top m)
  obtain ⟨b, hb, heq⟩ := hB x
    (by simpa only [hx, laurentCharacter, mul_assoc] using hsum)
    (by
      intro R hR hne
      simpa only [hx, laurentCharacter, mul_assoc] using hmin R hR hne)
  refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
  change ζ (v - w) * (χ v b / χ w b) = ζ (v - w) * laurentCharacter α (m (v - w))
  rw [map_sub, laurentCharacter_sub α hα, ← hx v, ← hx w]
  have hratio : χ v x / χ v b = χ w x / χ w b := by
    simpa only [χ, map_sub, laurentCharacter_sub α hα] using heq v hv w hw
  have hn (a : Fin n → ℤ) (y : Fin n → Fin r → ℤ) : χ a y ≠ 0 :=
    laurentCharacter_ne_zero α hα (f a y)
  have hcross := (div_eq_div_iff (hn v b) (hn w b)).mp hratio
  exact congrArg (ζ (v - w) * ·) ((div_eq_div_iff (hn w b) (hn w x)).mpr
    ((mul_comm (χ v b) (χ w x)).trans hcross.symm))

end Q475
