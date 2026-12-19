import CechChart

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1400
set_option backward.isDefEq.respectTransparency.types false

variable {R D F A : Type u} [CommRing R] [CommRing D] [Field F] [CommRing A]
  [Algebra D F] [Algebra R D] [Algebra R F] [IsScalarTower R D F] [Algebra R A]

theorem cancel_generic (s : D)
    (p q : Spec (CommRingCat.of (away D F s)) ⟶ Spec (CommRingCat.of R))
    (h : pointMap (awayMap (F := F) (R := R) s) ≫ p =
      pointMap (awayMap (F := F) (R := R) s) ≫ q) : p = q := by
  let f := Spec.preimage p
  let g := Spec.preimage q
  have hf : Spec.map f = p := Spec.map_preimage _
  have hg : Spec.map g = q := Spec.map_preimage _
  rw [← hf, ← hg, pointMap, ← Spec.map_comp, ← Spec.map_comp] at h
  have he := Scheme.Spec.map_injective h
  have hfg : f = g := by
    ext x
    have h' := congrArg Quiver.Hom.unop he
    exact congrArg (fun t => t.hom x) h'
  rw [← hf, ← hg, hfg]

theorem recover_base (s : D) {B : Scheme.{u}}
    (j : B ⟶ Spec (CommRingCat.of R)) (q : Spec (CommRingCat.of A) ⟶ B)
    (hq : q ≫ j = affineMap R A) (φ : A →ₐ[R] F)
    (z : Spec (CommRingCat.of (away D F s)) ⟶ Spec (CommRingCat.of A))
    (h : pointMap (awayMap (F := F) (R := R) s) ≫ z = pointMap φ) :
    (z ≫ q) ≫ j = affineMap R (away D F s) := by
  apply cancel_generic (F := F) s
  rw [Category.assoc, hq, ← Category.assoc, h, pointMap_over, pointMap_over]

end
end Bridge434.Cech

