module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Determinant
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-!
# Derivations and one-column changes of logarithmic charts
-/

@[expose] public section
noncomputable section

namespace Q472Jac

open Module OAI.NumberTheory.Vojta.Geometry

variable {K I : Type} [Field K] [CharZero K] {f : I → K}
    (b : Basis I K Ω[K⁄ℚ]) (j : I)

/-- The derivation dual to a logarithmic basis vector. -/
def chartDerivation : Derivation ℚ K K :=
  (b.coord j).compDer (KaehlerDifferential.D ℚ K)

lemma chartDerivation_apply (x : K) :
    chartDerivation b j x = x * b.coord j (dlog ℚ x) := by
  change b.coord j (KaehlerDifferential.D ℚ K x) = _
  rw [← self_smul_dlog, map_smul, smul_eq_mul]

lemma chartDerivation_of_coord {x : K} (hx : b.coord j (dlog ℚ x) = 0) :
    chartDerivation b j x = 0 := by
  rw [chartDerivation_apply, hx, mul_zero]

lemma chartDerivation_self (hb : ∀ i, b i = dlog ℚ (f i)) :
    chartDerivation b j (f j) = f j := by
  rw [chartDerivation_apply, ← hb j, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, mul_one]

lemma chartDerivation_other (hb : ∀ i, b i = dlog ℚ (f i)) {i : I} (hi : i ≠ j) :
    chartDerivation b j (f i) = 0 := by
  apply chartDerivation_of_coord
  classical
  simp [← hb i, Basis.coord_apply, Basis.repr_self, hi.symm]

variable [Fintype I] [DecidableEq I]

lemma chart_det (hb : ∀ i, b i = dlog ℚ (f i)) :
    b.det (fun i => dlog ℚ (f i)) = 1 := by
  rw [← funext hb, b.det_self]

/-- Fixing all columns of a basis but the j-th realizes the j-th coordinate. -/
lemma chart_det_coord (ω : Ω[K⁄ℚ]) :
    b.det (Function.update (⇑b) j ω) = b.coord j ω := by
  have h : b.det.toMultilinearMap.toLinearMap (⇑b) j = b.coord j := by
    apply b.ext
    intro i
    rw [MultilinearMap.toLinearMap_apply]
    change b.det (Function.update (⇑b) j (b i)) = b.coord j (b i)
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_eq_self, b.det_self, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same]
    · rw [show b.coord j (b i) = 0 by
        simp [Basis.coord_apply, Basis.repr_self, hi.symm]]
      exact b.det.map_eq_zero_of_eq _ (by simp [hi]) hi
  exact DFunLike.congr_fun h ω

/-- The determinant formula also holds at zero under the totalized dlog convention. -/
lemma chart_det_update (hb : ∀ i, b i = dlog ℚ (f i)) (x : K) :
    b.det (fun i => dlog ℚ (Function.update f j x i)) =
      x⁻¹ * chartDerivation b j x := by
  have h : (fun i => dlog ℚ (Function.update f j x i)) =
      Function.update (⇑b) j (dlog ℚ x) := by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi, hb i]
  rw [h, chart_det_coord, dlog, map_smul, smul_eq_mul]
  rfl

end Q472Jac
