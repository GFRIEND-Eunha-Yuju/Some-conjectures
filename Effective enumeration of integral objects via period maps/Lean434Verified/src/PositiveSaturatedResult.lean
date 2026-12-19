import PositiveSaturatedSeparate
import PositiveSaturatedClosed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

theorem core_closed {f : Eqns k} (hf : Valid T b f) :
    ∃ g : Eqns k, points g = core T f := by
  classical
  apply eqns_of_vanishing
  intro v hv
  by_cases h : v ∈ points f
  · obtain ⟨y, _, rfl⟩ := hf.1 _ h
    rw [core_iff] at hv
    push Not at hv
    obtain ⟨x, ⟨r, rfl, hr⟩, hx⟩ := hv
    change ¬ ∀ p ∈ f, aeval (coordinates T (r ≫ D.s)) p = 0 at hx
    push Not at hx
    obtain ⟨p, hp, hn⟩ := hx
    exact separate_bad_source T f y r hr p hp hn
  · change ¬ ∀ p ∈ f, aeval v p = 0 at h
    push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact ⟨p, fun _ hu => core_subset T f hu p hp, hn⟩

theorem saturate_valid {f : Eqns k} (hf : Valid T b f) :
    ∃ g : Eqns k, Valid T b g ∧ Saturated T g ∧ points g ⊆ points f ∧
      points g = core T f := by
  obtain ⟨g, hg⟩ := core_closed T b hf
  exact ⟨g, core_valid T b hf hg, core_saturated T hg, by rw [hg]; exact core_subset T f, hg⟩

theorem saturate_strict {f : Eqns k} (hf : Valid T b f) (hn : ¬ Saturated T f) :
    ∃ g : Eqns k, Valid T b g ∧ Saturated T g ∧ points g ⊂ points f := by
  obtain ⟨g, hg, hs, hsub, he⟩ := saturate_valid T b hf
  refine ⟨g, hg, hs, hsub, fun h => hn ?_⟩
  exact core_saturated T ((Set.Subset.antisymm h hsub).trans he)

#print axioms core_closed
#print axioms saturate_valid
#print axioms saturate_strict
end
end Positive
