import Q472.Abelian.UpstreamRigidity

/-!
# The affine action of an arbitrary scheme endomorphism on points

We apply rigidity to the defect of multiplicativity of the translated map.
Descent uses faithfulness on morphisms from a general test object.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace Q472.Geometry.Rigidity

universe u
variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]

set_option backward.isDefEq.respectTransparency false in
private theorem normalized_mul_algClosed [IsAlgClosed K] [IsIntegral (G ⊗ G).left]
    (f : G ⟶ G) {X : Over (Spec (.of K))} (x y : X ⟶ G) :
    ((x * y) ≫ f) / ((1 : X ⟶ G) ≫ f) =
      ((x ≫ f) / ((1 : X ⟶ G) ≫ f)) * ((y ≫ f) / ((1 : X ⟶ G) ≫ f)) := by
  let g : G ⟶ G := f / ((1 : G ⟶ G) ≫ f)
  have hg {T : Over (Spec (.of K))} : (1 : T ⟶ G) ≫ g = 1 := by
    simp only [g, GrpObj.comp_div, ← Category.assoc, MonObj.comp_one, div_eq_one]
  let F : G ⊗ G ⟶ G := ((fst G G * snd G G) ≫ g) / ((fst G G ≫ g) * (snd G G ≫ g))
  have eval {T : Over (Spec (.of K))} (p : T ⟶ G ⊗ G) :
      p ≫ F = (((p ≫ fst G G) * (p ≫ snd G G)) ≫ g) /
        (((p ≫ fst G G) ≫ g) * ((p ≫ snd G G) ≫ g)) := by
    simp only [F, GrpObj.comp_div, MonObj.comp_mul, ← Category.assoc]
  have hF := Faltings.rigidity G F
    (by simp only [eval, whiskerRight_fst, whiskerRight_snd, MonObj.one_eq_one,
      MonObj.comp_one, hg, _root_.one_mul, div_eq_one])
    (by simp only [eval, whiskerLeft_fst, whiskerLeft_snd, MonObj.one_eq_one,
      MonObj.comp_one, hg, _root_.mul_one, div_eq_one])
  have hxy := congrArg (fun k : G ⊗ G ⟶ G => lift x y ≫ k) hF
  simp only [eval, lift_fst, lift_snd, MonObj.one_eq_one, MonObj.comp_one, div_eq_one] at hxy
  simpa only [g, GrpObj.comp_div, ← Category.assoc, MonObj.comp_one] using hxy

variable [GeometricallyIntegral G.hom]

/-- Translating by the inverse of the image of the unit gives a multiplicative action. -/
theorem normalized_mul (f : G ⟶ G) {X : Over (Spec (.of K))} (x y : X ⟶ G) :
    ((x * y) ≫ f) / ((1 : X ⟶ G) ≫ f) =
      ((x ≫ f) / ((1 : X ⟶ G) ≫ f)) * ((y ≫ f) / ((1 : X ⟶ G) ≫ f)) := by
  let φ := Spec.map (CommRingCat.ofHom <| algebraMap K (AlgebraicClosure K))
  let G' := (Over.pullback φ).obj G
  have : IsProper G'.hom := by dsimp [G']; infer_instance
  have : IsIntegral (G' ⊗ G').left := by dsimp [G']; infer_instance
  let : GrpObj G' := Functor.grpObjObj
  apply (Over.pullback φ).map_injective
  simpa only [div_eq_mul_inv, Functor.map_mul, Functor.map_inv', Functor.map_comp,
    Functor.map_one] using normalized_mul_algClosed (G := G') ((Over.pullback φ).map f)
      ((Over.pullback φ).map x) ((Over.pullback φ).map y)

variable [IsCommMonObj G]

/-- The additive part of the self-map on rational points. -/
def linearPart (f : G ⟶ G) :
    Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G) →+
      Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G) where
  toFun x := Additive.ofMul ((x.toMul ≫ f) /
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f))
  map_zero' := by
    change Additive.ofMul (((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f) /
      ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f)) = Additive.ofMul 1
    rw [div_eq_one.mpr rfl]
  map_add' x y := congrArg Additive.ofMul (normalized_mul f x.toMul y.toMul)

/-- Translating the additive part recovers the self-map on rational points. -/
theorem linearPart_add_offset (f : G ⟶ G)
    (x : Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G)) :
    linearPart f x + Additive.ofMul ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f) =
      Additive.ofMul (x.toMul ≫ f) := by
  change Additive.ofMul (((x.toMul ≫ f) /
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f)) *
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ f)) = _
  rw [div_mul_cancel]

end Q472.Geometry.Rigidity
