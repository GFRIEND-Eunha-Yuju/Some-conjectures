import GaloisMatchTransition
import Mathlib.FieldTheory.Galois.Basic

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {b : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))

theorem galois_over (σ : M ≃ₐ[K] M) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b =
    Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b := by
  rw [← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap K M) ≫ CommRingCat.ofHom σ.toRingHom =
      CommRingCat.ofHom (algebraMap K M) := by
    ext x
    exact σ.commutes x
  rw [h]

def galoisArrow (σ : M ≃ₐ[K] M) : Spec (CommRingCat.of M) ⟶ D.R :=
  F.transition (Spec.map (CommRingCat.ofHom σ.toRingHom)) (galois_over (b := b) σ)

theorem galoisArrow_t (σ : M ≃ₐ[K] M) :
    F.galoisArrow σ ≫ D.t = F.anchor :=
  F.transition_t _ (galois_over (b := b) σ)

theorem galoisArrow_s (σ : M ≃ₐ[K] M) :
    F.galoisArrow σ ≫ D.s = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ F.anchor :=
  F.transition_s _ (galois_over (b := b) σ)

theorem galoisArrow_mul (σ τ : M ≃ₐ[K] M) :
    F.galoisArrow (σ * τ) =
      D.join (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ F.galoisArrow τ)
        (F.galoisArrow σ)
        (by rw [Category.assoc, F.galoisArrow_t, F.galoisArrow_s]) := by
  refine Eq.trans ?_ (F.transition_comp _ _ (galois_over (b := b) σ) (galois_over (b := b) τ))
  unfold galoisArrow
  congr 1
  rw [← Spec.map_comp] <;> rfl

theorem galoisArrow_one :
    F.galoisArrow (1 : M ≃ₐ[K] M) = F.anchor ≫ D.unit := by
  have h : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
      𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
  unfold galoisArrow
  refine Eq.trans ?_ F.transition_id
  congr 1

#print axioms galoisArrow_mul
#print axioms galoisArrow_one
end
end Bridge434.Cech.Datum.Frame


