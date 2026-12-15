import CechTwist

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} (c d : Twist K D x)

def Gauge : Prop :=
  ∃ h : Spec (CommRingCat.of M) ⟶ D.R, ∃ hs : h ≫ D.s = x, ∃ ht : h ≫ D.t = x,
    ∀ σ : M ≃ₐ[K] M,
      D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ h) (d.arrow σ)
        (by rw [Category.assoc, ht, d.source]) =
      D.join (c.arrow σ) h (by rw [c.target, hs])

end
end Bridge434.Cech.Twist
