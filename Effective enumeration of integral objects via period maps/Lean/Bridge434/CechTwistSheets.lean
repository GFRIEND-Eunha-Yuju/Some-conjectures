import CechTwist
import IntSheets

open AlgebraicGeometry CategoryTheory Q478.Forms
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type} [MulAction (M ≃ₐ[K] M) B]
  (r : B → {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (hr : ∀ σ b, r (σ • b) = c.move σ (r b))
  {A : Type} [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A))

def sourceCoord (b : B) : A →+* M :=
  (Spec.preimage ((r b).val ≫ D.s ≫ i)).hom

theorem sourceCoord_spec (b : B) :
    Spec.map (CommRingCat.ofHom (sourceCoord r i b)) = (r b).val ≫ D.s ≫ i :=
  Spec.map_preimage _

include hr in
theorem sourceCoord_smul (σ : M ≃ₐ[K] M) (b : B) (a : A) :
    sourceCoord r i (σ • b) a = σ (sourceCoord r i b a) := by
  have h : Spec.map (CommRingCat.ofHom (sourceCoord r i (σ • b))) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (sourceCoord r i b)) := by
    rw [sourceCoord_spec, sourceCoord_spec, hr, ← Category.assoc, move_source]
    simp only [Category.assoc]
  rw [← Spec.map_comp] at h
  have he := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  exact congrArg (fun t : CommRingCat.of A ⟶ CommRingCat.of M => t.hom a) he

def sourceSheets (hr : ∀ σ b, r (σ • b) = c.move σ (r b))
    (i : D.U ⟶ Spec (CommRingCat.of A)) : A →+* sheetAlgebra K M B where
  toFun a := ⟨fun b => sourceCoord r i b a, fun σ b => c.sourceCoord_smul r hr i σ b a⟩
  map_one' := Subtype.ext (funext fun b => map_one (sourceCoord r i b))
  map_zero' := Subtype.ext (funext fun b => map_zero (sourceCoord r i b))
  map_add' a a' := Subtype.ext (funext fun b => map_add (sourceCoord r i b) a a')
  map_mul' a a' := Subtype.ext (funext fun b => map_mul (sourceCoord r i b) a a')

theorem sourceSheets_eval (b : B) (a : A) :
    (sheetEvaluation K M b (c.sourceSheets r hr i a) : M) = sourceCoord r i b a := rfl

theorem sourceSheets_map (b : B) (l : List A) :
    (l.map (c.sourceSheets r hr i)).map (fun f => f.val b) =
      l.map (sourceCoord r i b) := by
  rw [List.map_map]
  rfl

#print axioms sourceSheets
#print axioms sourceSheets_eval
end
end Bridge434.Cech.Twist
