import PositiveImage
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false
variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  {s : List (𝓞 K)} {V W : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
  {δ : Datum D a} {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  (F : δ.Frame (jointBase K ≫ b))

theorem conjugate_graph (h : K ≤ E)
    (G : (Spec (CommRingCat.of qbar) ⟶ D.U) → Set (Spec (CommRingCat.of qbar) ⟶ W))
    (w : Spec (CommRingCat.of qbar) ⟶ W)
    (stable : ∀ (σ : GK E) x y, y ∈ G x →
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ y ∈
        G (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x))
    (safe : ∀ x, OrbitChart.Rel (D := D) x F.anchor → w ∈ G x)
    (σ : GK E) : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ w ∈ G F.anchor := by
  letI := positivePointAction E D.U
  have he : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (σ⁻¹).val.toRingHom) ≫ F.anchor = F.anchor :=
    smul_inv_smul σ F.anchor
  have hh := stable σ _ w (safe _ (anchor_conjugate F h σ⁻¹))
  rw [he] at hh
  exact hh

#print axioms conjugate_graph
end
end Positive
