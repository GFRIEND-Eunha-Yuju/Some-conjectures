import Q473.HeightBridge.ChartDomain
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Division

universe u
variable {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The map on generic stalks is an extension of fields of characteristic
zero, hence formally smooth. -/
theorem generic_smooth_of_dominant [IsIntegral X] [IsIntegral Y]
    (base : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [LocallyOfFinitePresentation f] :
    genericPoint X ∈ f.smoothLocus := by
  have he : f (genericPoint X) = genericPoint Y := by
    apply ((genericPoint_spec Y).eq _).symm
    have h := (genericPoint_spec X).image f.continuous
    have hd : Dense (Set.range f) := f.denseRange
    rw [Set.image_univ, hd.closure_eq] at h
    exact h
  have := LocallyOfFiniteType.stalkMap f (genericPoint X)
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(f.stalkMap (genericPoint X)).hom]
  have hfield : IsField (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [he]
    exact Field.toIsField Y.functionField
  have : CharZero (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [he]
    exact Q473.Height.ChartDomain.fieldCharZero base
  let : Field (Y.presheaf.stalk (f (genericPoint X))) := hfield.toField
  let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
  exact Algebra.FormallySmooth.of_perfectField

theorem smoothLocus_translated (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (a : X ⟶ X) (b : Y ⟶ Y) [IsIso a] [IsIso b]
    (h : a ≫ f = f ≫ b) (x : X) (hx : a x ∈ f.smoothLocus) :
    x ∈ f.smoothLocus := by
  rw [← a.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    Scheme.Hom.mem_smoothLocus, h,
    Scheme.Hom.stalkMap_comp] at hx
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (b.stalkMap (f x))
    (f.stalkMap x)).mp hx

end Q473.Division
