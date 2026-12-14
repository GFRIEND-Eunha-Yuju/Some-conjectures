import Q474.Geometry.EffStalkDivision

open AlgebraicGeometry OAI.NumberTheory.Transcendence LineBundle
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X]

theorem isomorphic_generic_units (L M : X.Line) :
    L.Isomorphic M ↔ ∃ f : X.Fn, f ≠ 0 ∧
      ∀ x : X, ∃ a : X.Os x, IsUnit a ∧ X.toFn x a = (M/L).coeff x * f := by
  constructor
  · rintro ⟨u,hu⟩
    have h := principal_mul_eq_iff.mp hu
    refine ⟨X.atGen u.val,(u.isUnit.map X.atGen).ne_zero,fun x => ?_⟩
    exact ⟨u.val x,Pi.isUnit_iff.mp u.isUnit x,(h x).toFn⟩
  · rintro ⟨f,_,h⟩
    choose a ha he using h
    have hu : IsUnit (a : X.Raw) := Pi.isUnit_iff.mpr ha
    refine ⟨hu.unit,principal_mul_eq_iff.mpr ?_⟩
    change (M/L).Reg a
    have hg : X.atGen a = f := by
      simpa only [X.atGen_apply,X.toFn_genericPoint,coeff_genericPoint,one_mul] using
        he (genericPoint X)
    intro x
    apply regAt_iff_toFn.mpr
    rw [hg]
    exact Filter.Eventually.of_forall he

end Q474.Geometry
