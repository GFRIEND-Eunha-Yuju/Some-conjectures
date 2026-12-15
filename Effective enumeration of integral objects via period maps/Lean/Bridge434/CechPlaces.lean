import CechPlace
import CechGenericPoint

open AlgebraicGeometry CategoryTheory NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of A) ⟶ B) (S : Finset A)

theorem charts_from_places (hq : q ≫ j = affineMap (𝓞 K) A)
    (hS : Algebra.adjoin (𝓞 K) (S : Set A) = ⊤)
    [Nonempty (Place j)] (w : ∀ v : Place j, Witness j S v.1) :
    ∃ (s : ∀ v : Place j, 𝓞 (w v).L)
      (ψ : ∀ v : Place j, Spec (CommRingCat.of (away (𝓞 (w v).L) (w v).L (s v))) ⟶
        Spec (CommRingCat.of A)),
      (∀ v, s v ∉ (w v).prime.asIdeal) ∧
      (∀ v, Etale (ψ v ≫ q)) ∧ (∀ b : B, ∃ v, ∃ x, (ψ v ≫ q) x = b) ∧
      ∀ v, pointMap (awayMap (F := (w v).L) (R := 𝓞 K) (s v)) ≫ ψ v = pointMap (w v).point := by
  classical
  choose s hs using fun (v : Place j) => chart_above j q S hq hS v.1 (w v)
  choose ψ ht using fun v => (hs v).2
  refine ⟨s, ψ, fun v => (hs v).1, fun v => (ht v).1, ?_, fun v => (ht v).2.2⟩
  intro b
  by_cases hb : (basePrime j b).asIdeal = ⊥
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Place j))
    obtain ⟨x, _⟩ := (ht i).2.1
    haveI : Etale (ψ i ≫ q) := (ht i).1
    obtain ⟨y, hy⟩ := genericPoint_mem_range ((ψ i ≫ q) ≫ j) ⟨x⟩ (basePrime j b) hb
    refine ⟨i, y, j.isOpenEmbedding.injective ?_⟩
    exact hy
  · exact ⟨⟨b, hb⟩, (ht ⟨b, hb⟩).2.1⟩

#print axioms charts_from_places
end
end Bridge434.Cech

