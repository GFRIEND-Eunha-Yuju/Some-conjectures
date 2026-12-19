import WholeCertificates
import PlaceBoundary

/-! # One checked program for both the geometric and the arithmetic criteria

The search here is `Whole.partrec_enumerate`, not the older normal-step search.
The proof for a normal step factors through the geometric certificate, and no
step or witness is read from the input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v
namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

variable {c : Input} {R : List Word → Prop}

/-- The finite equations already give the presentation needed to pass from
normalization to the arithmetic certificate. -/
theorem admits_of_interprets (hR : Interprets.{u,v} c R) : Admits.{u,v} c R := by
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE step =>
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    exact .chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
      (certificates_of_normal T h.generic (ofEquations T.l T.generate E hE) step)

/-- Canonicalizing the input changes none of the geometric hypotheses. -/
theorem Admits.prepared (hR : Admits.{u,v} c R) :
    PlaceSyntax.parse c = some (prepare c) ∧ Admits.{u,v} (prepare c) R := by
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE cover =>
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    refine ⟨by rw [PlaceSyntax.parse,ite_eq_left (readable_of_represents rep h)], ?_⟩
    exact .chart K rows d w k r _ _ _ E unitCode _ (represents_prepare rep) S h D F t U A B T
      (by simpa only [Function.comp_apply,read_clip] using hv)
      (by simpa only [Function.comp_apply,read_clip,join_clip] using H)
      (by simpa only [Function.comp_apply,read_clip] using hq) hE cover

/-- Normalization of names preserves each position of an exact output. -/
theorem Admits.finish (hR : Admits.{u,v} c R) {l : List Word} (hl : R l) :
    PlaceDeep.finish l = l.map canon ∧ R (PlaceDeep.finish l) := by
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE cover =>
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    have he := exactList_canon hl
    rw [PlaceDeep.finish,he.distinct.dedup]
    exact ⟨rfl,he⟩

/-- The same algorithm for both promises. -/
def program : Input →. Reply := PlaceDeep.run (Positive.Whole.partrec_enumerate.{u,v}).choose

theorem partrec_program : Partrec program.{u,v} :=
  partrec_run (Positive.Whole.partrec_enumerate.{u,v}).choose_spec.1

theorem program_correct (hR : Admits.{u,v} c R) :
    ∃ l, program.{u,v} c = Part.some (some l) ∧ R l := by
  obtain ⟨hz, hi⟩ := hR.prepared
  obtain ⟨m, hm, hr⟩ := (Positive.Whole.partrec_enumerate.{u,v}).choose_spec.2 _ _ hi
  exact ⟨_,(run_accept _ c _).mpr ⟨_,hz,m,hm,rfl⟩,(hi.finish hr).2⟩

theorem program_of_normal (hR : Interprets.{u,v} c R) :
    ∃ l, program.{u,v} c = Part.some (some l) ∧ R l :=
  program_correct (admits_of_interprets hR)

/-- The decoded words index the actual essential image, including its cardinality. -/
theorem unique_answer {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} {T : Chart D U A B d w k}
    {F : Target.{v,u} (placeOpen K s).toScheme} {M : Presentation F D}
    {b : Sp K ⟶ (placeOpen K s).toScheme}
    (hR : Admits.{u,v} c (ExactList T M b)) :
    ∃! l, PlaceBoundary.Answer program.{u,v} c T M b l := by
  obtain ⟨l,hl,exactL⟩ := program_correct hR
  obtain ⟨fin,_,hc⟩ := exact_count (mem_answers.mpr hl) exactL
  refine ⟨l,⟨exactL,hl,(run_success hl).1,fin,hc⟩,?_⟩
  exact fun m hm ↦ Part.mem_unique (mem_answers.mpr hm.reply) (mem_answers.mpr hl)

#print axioms admits_of_interprets
#print axioms Admits.prepared
#print axioms Admits.finish
#print axioms partrec_program
#print axioms program_correct
#print axioms program_of_normal
#print axioms unique_answer
end Positive.Whole
end
