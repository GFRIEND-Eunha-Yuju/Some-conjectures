import EtaleArrowCard
import EtaleFrameCard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem Atlas.endpoint_card {S : Scheme.{0}} (D : Atlas S)
    {R A Ω : Type} [CommRing R] [CommRing A] [Algebra R A] [Field Ω] [Algebra R Ω]
    {n : ℕ} (e : Fin n → A) (he : Submodule.span R (Set.range e) = ⊤)
    {i : Spec (CommRingCat.of R) ⟶ pullback D.p D.p}
    {j : Spec (CommRingCat.of A) ⟶ D.R}
    (sq : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (pullback.lift D.s D.t D.over) i)
    (z w : Spec (CommRingCat.of Ω) ⟶ D.U)
    (hz : Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ i ≫ pullback.fst D.p D.p = z)
    (hw : Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ i ≫ pullback.snd D.p D.p = w) :
    Finite {r : Spec (CommRingCat.of Ω) ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = w} ∧
    Nat.card {r : Spec (CommRingCat.of Ω) ⟶ D.R // r ≫ D.s = z ∧ r ≫ D.t = w} ≤ n := by
  apply Q478.External.arrow_card_of_pullback (Ω := Ω) e he sq Subtype.val Subtype.val_injective
  intro r
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, hz]
    exact r.property.1
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, hw]
    exact r.property.2

#print axioms Atlas.endpoint_card
end Bridge434.Cech
