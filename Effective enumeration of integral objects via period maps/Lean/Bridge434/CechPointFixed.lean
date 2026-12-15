import CechAffineFixed
import CechAffineNeighborhood
import CechGK

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open scoped Topology

namespace Bridge434.Cech
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem point_eventually {X Y : Scheme.{u}} {F : Type u} [Field F]
    {ι : Type v} {l : Filter ι} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (z : Spec (CommRingCat.of F) ⟶ X) (k : ι → F →+* F)
    (hbase : ∀ᶠ i in l, Spec.map (CommRingCat.ofHom (k i)) ≫ z ≫ f = z ≫ f)
    (hfix : ∀ x : F, ∀ᶠ i in l, k i x = x) :
    ∀ᶠ i in l, Spec.map (CommRingCat.ofHom (k i)) ≫ z = z := by
  obtain ⟨R, A, i, j, φ, hi, hj, hφ, he, y, rfl⟩ := affine_neighborhood f z
  have hb : ∀ᶠ t in l, Spec.map (CommRingCat.ofHom (k t)) ≫ y ≫ Spec.map φ =
      y ≫ Spec.map φ := by
    filter_upwards [hbase] with t ht
    apply (cancel_mono j).mp
    simpa only [Category.assoc, he] using ht
  filter_upwards [affine_point_eventually φ hφ y k hb hfix] with t ht
  rw [← Category.assoc, ht]

theorem gk_point_eventually (K : IntermediateField ℚ ℂ) [NumberField K]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (z : Spec (CommRingCat.of qbar) ⟶ X)
    (hbase : ∀ᶠ σ : GK K in 𝓝 1, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
      z ≫ f = z ≫ f) :
    ∀ᶠ σ : GK K in 𝓝 1, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ z = z :=
  point_eventually f z (fun σ : GK K => σ.val.toRingHom) hbase (eventually_fix K)

#print axioms gk_point_eventually
end Bridge434.Cech
