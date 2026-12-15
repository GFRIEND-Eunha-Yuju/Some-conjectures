import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]

structure Twist (K : Type) [Field K] [Algebra K M] (D : Atlas S)
    (x : Spec (CommRingCat.of M) ⟶ D.U) where
  arrow : (M ≃ₐ[K] M) → (Spec (CommRingCat.of M) ⟶ D.R)
  source : ∀ σ, arrow σ ≫ D.s = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x
  target : ∀ σ, arrow σ ≫ D.t = x
  unit : arrow 1 = x ≫ D.unit
  cocycle : ∀ σ τ, arrow (σ * τ) =
    D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ arrow τ) (arrow σ)
      (by rw [Category.assoc, target, source])

namespace Twist
variable {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)

def move (σ : M ≃ₐ[K] M) (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x} :=
  ⟨D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val) (c.arrow σ)
    (by rw [Category.assoc, r.property, c.source]), by rw [Atlas.join_t, c.target]⟩

theorem move_source (σ : M ≃ₐ[K] M)
    (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    (c.move σ r).val ≫ D.s = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val ≫ D.s := by
  dsimp only [move]
  rw [Atlas.join_s, Category.assoc]

variable [GroupoidLaws D]

theorem move_one (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    c.move 1 r = r := by
  apply Subtype.ext
  dsimp only [move]
  refine Eq.trans ?_ (GroupoidLaws.right (D := D) r.val)
  congr 1
  · have h : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
        𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
    rw [h, Category.id_comp]
  · rw [c.unit, ← Category.assoc, r.property]

theorem move_mul (σ τ : M ≃ₐ[K] M)
    (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    c.move (σ * τ) r = c.move σ (c.move τ r) := by
  apply Subtype.ext
  dsimp only [move]
  have h := D.pre_join (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ r.val) (c.arrow τ)
    (by rw [Category.assoc, r.property, c.source])
  symm
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ r.val)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ c.arrow τ) (c.arrow σ)
    (by rw [Category.assoc, Category.assoc, Category.assoc, r.property, c.source])
    (by rw [Category.assoc, c.target, c.source])).trans ?_)
  · congr 1 <;> exact h
  · congr 1
    · rw [← Category.assoc, ← Spec.map_comp] <;> rfl
    · exact (c.cocycle σ τ).symm

def action : MulAction (M ≃ₐ[K] M) {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x} where
  smul := c.move
  one_smul := c.move_one
  mul_smul := c.move_mul

#print axioms action
#print axioms move_source
end Twist
end
end Bridge434.Cech
