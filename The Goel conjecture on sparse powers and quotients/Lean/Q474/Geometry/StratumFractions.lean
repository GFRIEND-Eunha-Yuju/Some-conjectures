import Q474.Geometry.TorusStratum
import Mathlib.AlgebraicGeometry.FunctionField

/-! Fractions of the original coordinates exhaust the function field of an
integral affine stratum. This uses the closed immersion, not an assumption
of geometric integrality. -/

open AlgebraicGeometry CategoryTheory

namespace Q474.Geometry

variable {R : Type} [CommRing R] {W : Scheme.{0}} [IsIntegral W]

theorem stratum_fractions (i : W ⟶ Sp R) [IsClosedImmersion i] (x : W.Fn) :
    ∃ a d, i.spFn d ≠ 0 ∧ i.spFn a = x * i.spFn d := by
  obtain ⟨ha, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  have hφ (r : R) : i.spFn r =
      W.germOs ⊤ (genericPoint W) trivial (i.appTop (Sp.global r)) := by
    rw [Scheme.Hom.spFn_apply, W.atGen_apply]
    erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
      Scheme.Hom.mapOs_germOs]
    rfl
  have : Nonempty (⊤ : W.Opens) := ⟨⟨genericPoint W, trivial⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen W ⊤ (isAffineOpen_top W)
  obtain ⟨⟨a, d⟩, he⟩ :=
    IsLocalization.surj (S := W.functionField) (nonZeroDivisors Γ(W, ⊤)) x
  have hd : algebraMap Γ(W, ⊤) W.functionField d.val ≠ 0 :=
    (IsLocalization.map_units W.functionField d).ne_zero
  obtain ⟨a', ha'⟩ := hs a
  obtain ⟨d', hd'⟩ := hs d.val
  obtain ⟨a'', rfl⟩ := Sp.global.surjective a'
  obtain ⟨d'', rfl⟩ := Sp.global.surjective d'
  refine ⟨a'', d'', ?_, ?_⟩
  · rw [hφ, hd']
    exact hd
  · rw [hφ, hφ, ha', hd']
    exact he.symm

end Q474.Geometry
