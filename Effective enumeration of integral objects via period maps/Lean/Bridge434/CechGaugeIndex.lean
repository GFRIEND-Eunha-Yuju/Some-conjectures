import CechGaugeMove
import CechTwistIndex
import CechTwistSheets

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {c d : Twist K D x}
  {B C : Type}
  (r : B ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})
  (t : C ≃ {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x})

theorem Gauge.indexEquiv (g : c.Gauge d) :
    letI := c.indexAction r
    letI := d.indexAction t
    ∃ e : B ≃ C, (∀ (σ : M ≃ₐ[K] M) b, e (σ • b) = σ • e b) ∧
      (∀ b, (t (e b)).val ≫ D.s = (r b).val ≫ D.s) ∧
      ∀ (A : Type) [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) (b : B),
        sourceCoord t i (e b) = sourceCoord r i b := by
  letI := c.indexAction r
  letI := d.indexAction t
  obtain ⟨h, hs, ht, hg⟩ := g
  let e := (r.trans (postEquiv h hs ht)).trans t.symm
  have he (b : B) : t (e b) = postEquiv h hs ht (r b) := t.apply_symm_apply _
  have hs' (b : B) : (t (e b)).val ≫ D.s = (r b).val ≫ D.s := by
    rw [he, postEquiv_source]
  refine ⟨e, ?_, hs', ?_⟩
  · intro σ b
    apply t.injective
    rw [he, c.indexAction_apply r, d.indexAction_apply t, he]
    exact postEquiv_move (c := c) (d := d) h hs ht hg σ (r b)
  · intro A _ i b
    unfold sourceCoord
    rw [← Category.assoc, hs', Category.assoc]

#print axioms Gauge.indexEquiv
end
end Bridge434.Cech.Twist
