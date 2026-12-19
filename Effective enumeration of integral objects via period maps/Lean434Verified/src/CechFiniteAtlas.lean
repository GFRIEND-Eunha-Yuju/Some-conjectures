import CechPlaces
import CechFiniteCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)

theorem finite_atlas_of_places [CompactSpace B] (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    [Nonempty (Place j)] (w : ∀ v : Place j, Witness j S v.1) :
    ∃ (I : Finset (Place j)) (s : ∀ v : Place j, 𝓞 (w v).L)
      (a : (∐ fun i : I => Spec (CommRingCat.of (away (𝓞 (w i.val).L) (w i.val).L (s i.val)))) ⟶ B)
      (z : (∐ fun i : I => Spec (CommRingCat.of (away (𝓞 (w i.val).L) (w i.val).L (s i.val)))) ⟶
        Spec (CommRingCat.of A)),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, s i.val ∉ (w i.val).prime.asIdeal ∧
        pointMap (awayMap (F := (w i.val).L) (R := 𝓞 K) (s i.val)) ≫
          Sigma.ι (fun k : I => Spec (CommRingCat.of
            (away (𝓞 (w k.val).L) (w k.val).L (s k.val)))) i ≫ z = pointMap (w i.val).point := by
  obtain ⟨s, ψ, hs, he, hall, hg⟩ := charts_from_places j q S hq hS w
  let Y : Place j → Scheme.{u} :=
    fun i => Spec (CommRingCat.of (away (𝓞 (w i).L) (w i).L (s i)))
  obtain ⟨I, _, het, hsur, z, ⟨hz, hi⟩, _⟩ := finite_coproduct_cover (X := Y)
    (fun i => ψ i ≫ q) he hall q ψ (fun _ => rfl)
  refine ⟨I, s, _, z, het, hsur, hz, ?_⟩
  intro i
  refine ⟨hs i.val, ?_⟩
  rw [hi]
  exact hg i.val

#print axioms finite_atlas_of_places
end
end Bridge434.Cech
