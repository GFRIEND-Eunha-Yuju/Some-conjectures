import CechInertiaFibers
import CechHasPlace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K]
  {B U : Scheme.{0}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : U ⟶ B) [CompactSpace B] [Nonempty B]

theorem family_cover (Y : Place j → Scheme.{0}) (ψ : ∀ v, Y v ⟶ U)
    (he : ∀ v, Etale (ψ v ≫ q)) (hv : ∀ v, ∃ x, (ψ v ≫ q) x = v.val) :
    ∃ (I : Finset (Place j)) (a : (∐ fun i : I => Y i.val) ⟶ B)
      (z : (∐ fun i : I => Y i.val) ⟶ U),
      Etale a ∧ Surjective a ∧ z ≫ q = a ∧
      ∀ i : I, Sigma.ι (fun k : I => Y k.val) i ≫ z = ψ i.val := by
  have hall : ∀ b : B, ∃ v, ∃ x, (ψ v ≫ q) x = b := by
    intro b
    by_cases hb : (basePrime j b).asIdeal = ⊥
    · obtain ⟨i⟩ := has_place j
      obtain ⟨x, _⟩ := hv i
      haveI : Etale (ψ i ≫ q) := he i
      obtain ⟨y, hy⟩ := genericPoint_mem_range ((ψ i ≫ q) ≫ j) ⟨x⟩ (basePrime j b) hb
      refine ⟨i, y, j.isOpenEmbedding.injective ?_⟩
      exact hy
    · exact ⟨⟨b, hb⟩, hv ⟨b, hb⟩⟩
  obtain ⟨I, _, het, hsur, z, ⟨hz, hi⟩, _⟩ := finite_coproduct_cover (X := Y)
    (fun i => ψ i ≫ q) he hall q ψ (fun _ => rfl)
  exact ⟨I, _, z, het, hsur, hz, hi⟩

#print axioms family_cover
end
end Bridge434.Cech
