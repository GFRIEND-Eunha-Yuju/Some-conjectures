import EtaleSplitSpec
import GaloisMatchCover

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem galois_same_lift {K M Ω : Type} [Field K] [Field M] [Field Ω] [Algebra K M]
    (L : IntermediateField K M) (i : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of M))
    (σ τ : M ≃ₐ[K] M) :
    (i ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L M)) =
     i ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L M))) ↔ τ⁻¹ * σ ∈ L.fixingSubgroup := by
  let f : M →+* Ω := (Spec.preimage i).hom
  have hi : Spec.map (CommRingCat.ofHom f) = i := Spec.map_preimage _
  obtain ⟨_, hsurj, hflat⟩ := field_fpqc f
  haveI : Epi i := by
    rw [← hi]
    exact Flat.epi_of_flat_of_surjective _
  rw [← galois_same_restriction, cancel_epi, ← Spec.map_comp, ← Spec.map_comp]
  constructor
  · intro h x
    have hb := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
    exact congrArg (fun k : CommRingCat.of L ⟶ CommRingCat.of M => k.hom x) hb
  · intro h
    apply congrArg Spec.map
    ext x
    exact h x

#print axioms galois_same_lift
end Bridge434.Cech
