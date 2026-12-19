import CechTwistFrame

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {b : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))

theorem targetEquiv_fixed (σ : M ≃ₐ[K] M)
    (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor}) :
    F.galoisTwist.move σ r = r ↔
      (F.targetEquiv r).restrict _ (galois_over (b := b) σ) = F.targetEquiv r := by
  rw [← F.targetEquiv_move]
  exact F.targetEquiv.injective.eq_iff.symm

def targetEquiv_fixedBy (H : Subgroup (M ≃ₐ[K] M)) :
    {r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor} //
      ∀ σ ∈ H, F.galoisTwist.move σ r = r} ≃
    {G : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b) //
      ∀ σ ∈ H, G.restrict _ (galois_over (b := b) σ) = G} where
  toFun r := ⟨F.targetEquiv r.val, fun σ hσ => (F.targetEquiv_fixed σ r.val).mp (r.property σ hσ)⟩
  invFun G := ⟨F.targetEquiv.symm G.val, by
    intro σ hσ
    apply (F.targetEquiv_fixed σ _).mpr
    rw [Equiv.apply_symm_apply]
    exact G.property σ hσ⟩
  left_inv r := Subtype.ext (F.targetEquiv.symm_apply_apply r.val)
  right_inv G := Subtype.ext (F.targetEquiv.apply_symm_apply G.val)

#print axioms targetEquiv_fixedBy
end
end Bridge434.Cech.Datum.Frame
