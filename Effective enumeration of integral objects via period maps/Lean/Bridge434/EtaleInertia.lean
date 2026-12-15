import EtaleRigid
import EtaleExtend

open AlgebraicGeometry CategoryTheory IsLocalRing
namespace Q478.External

set_option backward.isDefEq.respectTransparency false

theorem generic_arrow_inertia {X Y : Scheme.{0}} (f : X ⟶ Y)
    [UniversallyClosed f] [FormallyUnramified f] [LocallyOfFiniteType f]
    {D K : Type} [CommRing D] [IsDomain D] [ValuationRing D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (u : Spec (CommRingCat.of K) ⟶ X) (p : Spec (CommRingCat.of D) ⟶ Y)
    (h : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ p)
    (σ : D →+* D) (τ : K →+* K)
    (hp : Spec.map (CommRingCat.ofHom σ) ≫ p = p)
    (hr : ∀ d, residue D (σ d) = residue D d)
    (ht : ∀ d, τ (algebraMap D K d) = algebraMap D K (σ d)) :
    Spec.map (CommRingCat.ofHom τ) ≫ u = u := by
  obtain ⟨v, hv, hvf⟩ := extend_generic_arrow f u p h
  have he : Spec.map (CommRingCat.ofHom σ) ≫ v = v := by
    apply etale_rigid f
    · rw [Category.assoc, hvf, hp]
    · have hres : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (residue D) =
          CommRingCat.ofHom (residue D) := by
        ext d
        exact hr d
      rw [← Category.assoc, ← Spec.map_comp, hres]
  have hc : CommRingCat.ofHom (algebraMap D K) ≫ CommRingCat.ofHom τ =
      CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap D K) := by
    ext d
    exact ht d
  rw [← hv, ← Category.assoc, ← Spec.map_comp, hc, Spec.map_comp, Category.assoc, he]

#print axioms generic_arrow_inertia
end Q478.External
