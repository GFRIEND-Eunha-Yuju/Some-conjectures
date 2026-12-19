import PositiveGaloisCore
import PositiveSaturatedResult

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

theorem stable_saturated {f : Eqns k} (hf : Valid T b f) :
    ∃ g : Eqns k, Valid T b g ∧ Saturated T g ∧ GaloisStable K g ∧ points g ⊆ points f := by
  classical
  have hw : WellFounded (fun u v : Eqns k => rank u < rank v) :=
    (rank_wf k).onFun (f := rank)
  induction f using hw.induction with
  | h f ih =>
    by_cases hs : Saturated T f
    · by_cases hg : GaloisStable K f
      · exact ⟨f, hf, hs, hg, Set.Subset.rfl⟩
      obtain ⟨σ, hv, hsub⟩ := galois_strict T b hf hg
      obtain ⟨u, hu, hu', hu'', h⟩ := ih _ (rank_lt hsub) hv
      exact ⟨u, hu, hu', hu'', h.trans hsub.1⟩
    obtain ⟨g, hv, _, hsub⟩ := saturate_strict T b hf hs
    obtain ⟨u, hu, hu', hu'', h⟩ := ih _ (rank_lt hsub) hv
    exact ⟨u, hu, hu', hu'', h.trans hsub.1⟩

#print axioms stable_saturated
end
end Positive
