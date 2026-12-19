import PositiveCoreTest
import PositiveGaloisTest
import PositiveGaloisCriteria
import PositiveEnumerate
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

def Branch (K : IntermediateField ℚ ℂ) (d : ℕ) (rel : Fin w → ZeroJoin.Code)
    (src : Fin k → ZeroJoin.Code) (geo : Eqns k → Eqns k → Prop) (u v : Eqns k) : Prop :=
  points v ⊂ points u ∧ (CoreTest d rel src u v ∨ GaloisTest K u v ∨ geo u v)

variable (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (rel j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (src j)))
    (geo : Eqns k → Eqns k → Prop)
include ha hq in
theorem branch_valid (sound : ∀ u v, Valid T b u → points v ⊂ points u → geo u v → Valid T b v)
    (u v : Eqns k) (hu : Valid T b u) (hv : Branch K d rel src geo u v) :
    Valid T b v ∧ points v ⊂ points u := by
  refine ⟨?_,hv.1⟩
  rcases hv with ⟨hsub, hc | ⟨σ,rfl⟩ | hg⟩
  · exact core_test_valid T b rel src ha hq hu hsub.1 hc
  · exact galoisCut_valid T b hu σ
  · exact sound _ _ hu hsub hg

include ha hq in
theorem branch_progress
    (progress : ∀ u, Valid T b u → Saturated T u → GaloisStable K u → (points u).Infinite →
      ∃ v, points v ⊂ points u ∧ geo u v) (u : Eqns k) (hu : Valid T b u) :
    (points u).Finite ∨ ∃ v, Branch K d rel src geo u v := by
  apply or_iff_not_imp_left.mpr
  intro hi
  by_cases hs : Saturated T u
  · by_cases hg : GaloisStable K u
    · obtain ⟨v,hl,hv⟩ := progress u hu hs hg hi
      exact ⟨v,hl,Or.inr (Or.inr hv)⟩
    obtain ⟨σ,_,hl⟩ := galois_strict T b hu hg
    exact ⟨_,hl,Or.inr (Or.inl ⟨σ,rfl⟩)⟩
  obtain ⟨v,hl,hv⟩ := core_test_progress T b rel src ha hq hu hs
  exact ⟨v,hl,Or.inl hv⟩

#print axioms branch_valid
#print axioms branch_progress
end
end Positive
