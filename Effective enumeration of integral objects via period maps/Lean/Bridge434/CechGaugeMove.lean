import CechGauge
import CechDivision

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {c d : Twist K D x}
  (h : Spec (CommRingCat.of M) ⟶ D.R) (hs : h ≫ D.s = x) (ht : h ≫ D.t = x)

def postEquiv (hs : h ≫ D.s = x) (ht : h ≫ D.t = x) :
    Equiv.Perm {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x} where
  toFun r := ⟨D.join r.val h (r.property.trans hs.symm), by rw [Atlas.join_t, ht]⟩
  invFun r := ⟨D.divide r.val h (r.property.trans ht.symm),
    by rw [Atlas.divide, Atlas.join_t, Category.assoc, D.inv_t, hs]⟩
  left_inv r := Subtype.ext (join_divide (D := D) r.val h (r.property.trans hs.symm))
  right_inv r := Subtype.ext (divide_join (D := D) r.val h (r.property.trans ht.symm))

theorem postEquiv_source (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    (postEquiv h hs ht r).val ≫ D.s = r.val ≫ D.s :=
  D.join_s _ _ _

theorem postEquiv_move
    (hg : ∀ σ : M ≃ₐ[K] M,
      D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ h) (d.arrow σ)
        (by rw [Category.assoc, ht, d.source]) =
      D.join (c.arrow σ) h (by rw [c.target, hs]))
    (σ : M ≃ₐ[K] M) (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = x}) :
    postEquiv h hs ht (c.move σ r) = d.move σ (postEquiv h hs ht r) := by
  apply Subtype.ext
  dsimp only [postEquiv, move]
  refine Eq.trans (GroupoidLaws.assoc (D := D)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val) (c.arrow σ) h
    (by rw [Category.assoc, r.property, c.source]) (by rw [c.target, hs])) ?_
  symm
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ h) (d.arrow σ)
    (by rw [Category.assoc, Category.assoc, r.property, hs])
    (by rw [Category.assoc, ht, d.source])).trans ?_)
  · apply Datum.join_congr
    · exact D.pre_join _ _ _ _
    · rfl
  · exact Datum.join_congr rfl (hg σ)

#print axioms postEquiv_move
end
end Bridge434.Cech.Twist
