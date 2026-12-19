import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Section

open AlgebraicGeometry CategoryTheory

namespace Positive

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem ret_rat_free (B : SchFT ℂ) [IsAffine B.X] (b : B ⟶ B) :
    letI := (Sp.pre (B.X.isoSpec.inv ≫ B.π)).toAlgebra
    ∀ (p : Γ(B.X, ⊤) →ₐ[ℂ] ℂ), (∀ x, p (b.hom.appTop x) = p x) →
      ∃ y : B.ratPt, b.pt y = y := by
  letI := (Sp.pre (B.X.isoSpec.inv ≫ B.π)).toAlgebra
  intro p hp
  have base_eq : p.toRingHom.comp (Sp.pre (B.X.isoSpec.inv ≫ B.π)) = RingHom.id ℂ :=
    RingHom.ext fun x => p.commutes x
  let y : B.ratPt := ⟨⟨Sp.map p.toRingHom ≫ B.X.isoSpec.inv⟩, by
    apply Scheme.pt.ext
    change (Sp.map p.toRingHom ≫ B.X.isoSpec.inv) ≫ B.π = Sp.map (RingHom.id ℂ)
    rw [Category.assoc]
    refine (congrArg (fun k => Sp.map p.toRingHom ≫ k) (Sp.map_pre (B.X.isoSpec.inv ≫ B.π)).symm).trans ?_
    rw [← Sp.map_comp, base_eq]⟩
  refine ⟨y, Subtype.ext (Scheme.pt.ext ?_)⟩
  change (Sp.map p.toRingHom ≫ B.X.isoSpec.inv) ≫ b.hom =
    Sp.map p.toRingHom ≫ B.X.isoSpec.inv
  apply (cancel_mono B.X.isoSpec.hom).mp
  simp only [Category.assoc, ← Scheme.isoSpec_hom_naturality b.hom,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  change Sp.map p.toRingHom ≫ Sp.map b.hom.appTop.hom = Sp.map p.toRingHom
  rw [← Sp.map_comp]
  have e : p.toRingHom.comp b.hom.appTop.hom = p.toRingHom := RingHom.ext hp
  exact congrArg Sp.map e

#print axioms ret_rat_free

end Positive
