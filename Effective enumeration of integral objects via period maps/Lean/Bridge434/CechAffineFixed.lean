import CechGenerators

open AlgebraicGeometry CategoryTheory Filter
namespace Bridge434.Cech
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {R A : CommRingCat.{u}} {F : Type u} [Field F]
  {ι : Type v} {l : Filter ι}

theorem affine_point_eventually (φ : R ⟶ A) (hf : φ.hom.FiniteType)
    (z : Spec (CommRingCat.of F) ⟶ Spec A) (k : ι → F →+* F)
    (hbase : ∀ᶠ i in l, Spec.map (CommRingCat.ofHom (k i)) ≫ z ≫ Spec.map φ =
      z ≫ Spec.map φ)
    (hfix : ∀ x : F, ∀ᶠ i in l, k i x = x) :
    ∀ᶠ i in l, Spec.map (CommRingCat.ofHom (k i)) ≫ z = z := by
  let g := Spec.preimage z
  have hg : Spec.map g = z := Spec.map_preimage _
  have hb : ∀ᶠ i in l, (k i).comp (g.hom.comp φ.hom) = g.hom.comp φ.hom := by
    filter_upwards [hbase] with i h
    rw [← hg, ← Spec.map_comp, ← Spec.map_comp] at h
    have hh := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
    exact congrArg CommRingCat.Hom.hom hh
  filter_upwards [finite_generators_ext φ.hom hf g.hom k hb hfix] with i hi
  rw [← hg, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact DFunLike.congr_fun hi a

#print axioms affine_point_eventually
end Bridge434.Cech
