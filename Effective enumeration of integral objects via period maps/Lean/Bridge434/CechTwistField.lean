import CechTwistSheets
import CechChart

open AlgebraicGeometry CategoryTheory Q478.Forms IntermediateField NumberField
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 2100
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type} [MulAction (M ≃ₐ[K] M) B]
  (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (hr : ∀ σ b, r (σ • b) = c.move σ (r b))
  {A : Type} [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A))

def sourceFieldMap (b : B) :
    A →+* fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b) :=
  (sheetEvaluation K M b).toRingHom.comp (c.sourceSheets r hr i)

theorem sourceFieldMap_spec (b : B) :
    affineMap (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)) M ≫
      Spec.map (CommRingCat.ofHom (c.sourceFieldMap r hr i b)) = (r b).val ≫ D.s ≫ i := by
  unfold affineMap
  rw [← Spec.map_comp, ← sourceCoord_spec r i b]
  apply congrArg Spec.map
  ext a : 1
  rfl

variable [NumberField K] [Algebra (𝓞 K) A]
  (j : S ⟶ Spec (CommRingCat.of (𝓞 K)))
  (hi : i ≫ affineMap (𝓞 K) A = D.p ≫ j)
  (hx : x ≫ D.p ≫ j = affineMap (𝓞 K) M)

include hi hx in
theorem sourceCoord_commutes (b : B) (a : 𝓞 K) :
    sourceCoord r i b (algebraMap (𝓞 K) A a) = algebraMap (𝓞 K) M a := by
  have h : Spec.map (CommRingCat.ofHom (sourceCoord r i b)) ≫ affineMap (𝓞 K) A =
      affineMap (𝓞 K) M := by
    rw [sourceCoord_spec, Category.assoc, Category.assoc, hi, ← Category.assoc D.s,
      D.over, Category.assoc, ← Category.assoc, (r b).property, hx]
  unfold affineMap at h
  rw [← Spec.map_comp] at h
  have he := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  exact congrArg (fun t : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of M => t.hom a) he

def sourcePoint (hi : i ≫ affineMap (𝓞 K) A = D.p ≫ j)
    (hx : x ≫ D.p ≫ j = affineMap (𝓞 K) M) (b : B) :
    A →ₐ[𝓞 K] fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b) :=
  { c.sourceFieldMap r hr i b with
    commutes' := by
      intro a
      apply Subtype.ext
      change sourceCoord r i b (algebraMap (𝓞 K) A a) = _
      rw [sourceCoord_commutes r i j hi hx]
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K M,
        IsScalarTower.algebraMap_apply (𝓞 K) K
          (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b))] <;> rfl }

theorem sourcePoint_eval (b : B) (a : A) :
    c.sourcePoint r hr i j hi hx b a = sheetEvaluation K M b (c.sourceSheets r hr i a) := rfl

theorem sourcePoint_spec (b : B) :
    affineMap (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)) M ≫
      pointMap (c.sourcePoint r hr i j hi hx b) = (r b).val ≫ D.s ≫ i :=
  c.sourceFieldMap_spec r hr i b

#print axioms sourcePoint_spec
end
end Bridge434.Cech.Twist
