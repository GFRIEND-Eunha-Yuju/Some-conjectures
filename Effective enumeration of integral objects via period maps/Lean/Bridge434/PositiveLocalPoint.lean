import PositiveLocalFrame
import PositiveLocalNorm
import OrbitChartBase

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
  {p : Nat.Primes} (ι : qbar →+* Qpbar p)
  {Y : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {a : Y ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a] {d : Datum D a}
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
  (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))

variable (F : d.Frame (jointBase K ≫ b))
  (hv : ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal)

include hb hv in
theorem positive_local_anchor :
    ∃ (x : Spec (CommRingCat.of qbar) ⟶ D.U)
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      OrbitChart.Rel (D := D) x F.anchor ∧ x ≫ D.p = jointBase K ≫ b ∧
      Spec.map (CommRingCat.ofHom ι) ≫ x =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z ∧
      ∀ g : localInertia K ι, Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ x = x := by
  obtain ⟨G, z, hz, hG⟩ := positive_local_frame K s ι b hb d hv
  obtain ⟨r, ⟨hr, he⟩, _⟩ := G.principal F
  refine ⟨G.anchor, z, ⟨r, ?_, (F.canAct_iff r).mp hr⟩, G.anchor_over, hz, ?_⟩
  · rw [← F.anchor_act r hr, he]
  intro g
  rw [← G.anchor_pull _ (positive_local_over K s ι b g), hG]

include hb hv in
theorem positive_local_point {A : Type} [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) :
    ∃ x : Spec (CommRingCat.of qbar) ⟶ D.U,
      OrbitChart.Rel (D := D) x F.anchor ∧ x ≫ D.p = jointBase K ≫ b ∧
      ∀ u : A, ‖ι ((Spec.preimage (x ≫ i)).hom u)‖ ≤ 1 ∧
        ∀ g : localInertia K ι, g.val (ι ((Spec.preimage (x ≫ i)).hom u)) =
          ι ((Spec.preimage (x ≫ i)).hom u) := by
  obtain ⟨x, z, hr, hx, hz, hg⟩ := positive_local_anchor K s ι b hb F hv
  exact ⟨x, hr, hx, fun u => ⟨positive_local_norm ι x z hz i u,
    fun g => positive_local_fixed ι g.val x (hg g) i u⟩⟩

#print axioms positive_local_anchor
#print axioms positive_local_point
end
end Q478.External
