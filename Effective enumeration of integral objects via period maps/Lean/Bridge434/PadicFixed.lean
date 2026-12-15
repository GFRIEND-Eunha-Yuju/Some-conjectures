import PadicAutomorphism
import EtaleInertia
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {p : Nat.Primes} {X Y : Scheme.{0}}

theorem padic_chart_fixed (g : GQp p) (hg : g ∈ inertia p)
    (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ X)
    (hz : Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ z ≫ f = z ≫ f) :
    Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ z = z := by
  apply etale_rigid f
  · exact (Category.assoc _ _ _).trans hz
  · rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ z) (inertiaMap_residue g hg)

theorem padic_arrow_fixed (g : GQp p) (hg : g ∈ inertia p)
    (f : X ⟶ Y) [UniversallyClosed f] [FormallyUnramified f] [LocallyOfFiniteType f]
    (u : Spec (CommRingCat.of (Qpbar p)) ⟶ X)
    (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ Y)
    (h : u ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z)
    (hz : Spec.map (CommRingCat.ofHom (inertiaMap g)) ≫ z = z) :
    Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ u = u := by
  letI : IsFractionRing (integers (Qpbar p)) (Qpbar p) :=
    (valuation_integers (K := Qpbar p)).isFractionRing
  exact generic_arrow_inertia f u z h (inertiaMap g) _ hz
    (DFunLike.congr_fun (inertiaMap_residue g hg))
    (DFunLike.congr_fun (inertiaMap_field g).symm)

#print axioms padic_chart_fixed
#print axioms padic_arrow_fixed
end Q478.External
