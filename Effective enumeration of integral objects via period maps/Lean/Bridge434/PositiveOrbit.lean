import PositiveOrbitAction
import PositiveOrbitOpen
import FieldJointTable

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
open scoped Topology
namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

theorem positive_orbit_descent (K : IntermediateField ℚ ℂ) [NumberField K]
    (B n : ℕ) (hB : (NumberField.discr K).natAbs ≤ B)
    {W : Scheme.{0}} (x : Spec (CommRingCat.of qbar) ⟶ W)
    (T : Set (Spec (CommRingCat.of qbar) ⟶ W)) (ht : T.Finite) (hn : Nat.card T ≤ n)
    (hx : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x ∈ T)
    (hu : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p →
        Spec.map (CommRingCat.ofHom (resK K ι g).val.toRingHom) ≫ x = x) :
    let M := commonField B (n * Module.finrank ℚ K)
    ∃! y : Spec (CommRingCat.of M) ⟶ W, jointBase M ≫ y = x := by
  exact int_scheme_fixed_unique _ x (positive_orbit_fixed K B n hB x T ht hn hx hu
    (positive_orbit_eventually K x T ht hx))

#print axioms positive_orbit_descent
end Bridge434.Cech
