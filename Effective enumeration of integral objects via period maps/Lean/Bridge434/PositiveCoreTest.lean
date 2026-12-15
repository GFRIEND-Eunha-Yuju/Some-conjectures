import PositiveCutFormula
import PositiveSaturatedResult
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


def CoreTest (d : ℕ) (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (u v : Eqns k) : Prop :=
  ∀ y ∈ points u, AllSources (d := d) rel src y (fun x => x ∈ points u) → y ∈ points v

variable (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (rel j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (src j)))
include ha hq in
theorem core_test_iff {u v : Eqns k} (hu : Valid T b u) :
    CoreTest d rel src u v ↔ core T u ⊆ points v := by
  constructor
  · rintro h _ ⟨y,rfl,hy⟩
    apply h _ (hy y (OrbitChart.rel_refl (D := D) y))
    exact (all_sources_iff T rel src ha hq y _).mpr hy
  intro h y hy hy'
  obtain ⟨x,_,rfl⟩ := hu.1 _ hy
  exact h ⟨x,rfl,(all_sources_iff T rel src ha hq x _).mp hy'⟩

include ha hq in
theorem core_test_valid {u v : Eqns k} (hu : Valid T b u) (sub : points v ⊆ points u)
    (test : CoreTest d rel src u v) : Valid T b v := by
  obtain ⟨g,hg,_,_,he⟩ := saturate_valid T b hu
  have hs := (core_test_iff T b rel src ha hq hu).mp test
  rw [← he] at hs
  exact ⟨fun x hx => hu.1 x (sub hx),fun δ F => hs (hg.2 δ F)⟩

include ha hq in
theorem core_test_progress {u : Eqns k} (hu : Valid T b u) (hn : ¬ Saturated T u) :
    ∃ v, points v ⊂ points u ∧ CoreTest d rel src u v := by
  obtain ⟨g,hg,hs,hsub,he⟩ := saturate_valid T b hu
  refine ⟨g,⟨hsub,fun h => hn ?_⟩,(core_test_iff T b rel src ha hq hu).mpr he.ge⟩
  exact core_saturated T ((Set.Subset.antisymm h hsub).trans he)

#print axioms core_test_valid
#print axioms core_test_progress
end
end Positive
