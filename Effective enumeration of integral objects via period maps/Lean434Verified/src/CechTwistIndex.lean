import CechTwist

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c : Twist K D x)
  {B : Type} (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})

def indexAction : MulAction (M ≃ₐ[K] M) B where
  smul σ b := r.symm (c.move σ (r b))
  one_smul b := by
    change r.symm (c.move 1 (r b)) = b
    rw [move_one, Equiv.symm_apply_apply]
  mul_smul σ τ b := by
    change r.symm (c.move (σ * τ) (r b)) = r.symm (c.move σ (r (r.symm (c.move τ (r b)))))
    rw [move_mul, Equiv.apply_symm_apply]

theorem indexAction_apply (σ : M ≃ₐ[K] M) (b : B) :
    letI := c.indexAction r
    r (σ • b) = c.move σ (r b) :=
  r.apply_symm_apply _

theorem indexAction_iff (σ : M ≃ₐ[K] M) (b d : B) :
    letI := c.indexAction r
    σ • b = d ↔ (r d).val =
      D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (r b).val) (c.arrow σ)
        (by rw [Category.assoc, (r b).property, c.source]) := by
  letI := c.indexAction r
  constructor
  · rintro rfl
    exact congrArg Subtype.val (c.indexAction_apply r σ b)
  · intro h
    apply r.injective
    exact (c.indexAction_apply r σ b).trans (Subtype.ext h.symm)

#print axioms indexAction_iff
end
end Bridge434.Cech.Twist
