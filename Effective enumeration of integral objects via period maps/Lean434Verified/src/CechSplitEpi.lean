import GaloisMatchCover

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem split_epi {M : Type} [Field M] {W : Scheme.{0}} [Nonempty W]
    (u : W ⟶ Spec (CommRingCat.of M)) : Epi u := by
  obtain ⟨w⟩ := ‹Nonempty W›
  let f : M →+* W.residueField w := (Spec.preimage (W.fromSpecResidueField w ≫ u)).hom
  have e : Spec.map (CommRingCat.ofHom f) = W.fromSpecResidueField w ≫ u :=
    Spec.map_preimage _
  obtain ⟨_, hs, hf⟩ := field_fpqc f
  haveI : Epi (W.fromSpecResidueField w ≫ u) := by
    rw [← e]
    exact Flat.epi_of_flat_of_surjective _
  exact epi_of_epi (W.fromSpecResidueField w) u

#print axioms split_epi
end Bridge434.Cech
