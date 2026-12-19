import SingleModelSearch
import PlaceDecode
import Mathlib.Computability.RE

/-!
# Checking the arithmetic input before running the search

`check` decides the existence of a typed arithmetic decoding with the total
readers of `PlaceRaw`. Its tests are the common operation arity and the
presentation of a finite set of places by distinct nonzero prime ideals.
It does not test the stack, the chart equations or either geometric criterion.

`checked f` returns `Part.some none` on rejection. A successful empty list is
`Part.some (some [])`. On a readable input the underlying search may still
be partial. The projection `answers` retains just the successful outputs for
use with the original `PlaceRaw.Covers` interface.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Output.PlaceDecodeSearch
open PlaceRaw PlaceDecode PlaceInput PlaceCodes PlacePresentation Active Positive.PathGeneration

/-- A total precheck on the raw, finite input alone. -/
def check (c : Input) : Bool := decide (Readable c)

theorem computable_check : Computable check := computable_readable

theorem check_iff (c : Input) : check c = true ↔ Decodes c := by
  rw [check, decide_eq_true_eq, readable_iff]

theorem check_iff_rows (c : Input) : check c = true ↔
    Arity c ∧ (∀ l ∈ placeRows c, ∃ v : FinPlace (baseField c), rowIdeal l = v.asIdeal) ∧
      ((placeRows c).map rowIdeal).Nodup := by
  rw [check, decide_eq_true_eq, Readable, presents_iff]

abbrev Reply := Option (List Word)

/-- Only the true branch invokes the search. -/
def checked (f : Input →. List Word) (c : Input) : Part Reply :=
  cond (check c) ((f c).map Option.some) (Part.some none)

theorem partrec_checked {f : Input →. List Word} (hf : Partrec f) : Partrec (checked f) :=
  Partrec.cond computable_check (Partrec.option_some_iff.mpr hf) (Partrec.const' (Part.some none))

theorem checked_of_readable (f : Input →. List Word) {c : Input} (h : Readable c) :
    checked f c = (f c).map Option.some := by
  simp [checked, check, h]

theorem checked_of_unreadable (f : Input →. List Word) {c : Input} (h : ¬ Readable c) :
    checked f c = Part.some none := by
  simp [checked, check, h]

theorem reject_iff (f : Input →. List Word) (c : Input) :
    checked f c = Part.some none ↔ ¬ Readable c := by
  by_cases h : Readable c
  · rw [checked_of_readable f h, Part.eq_some_iff, Part.mem_map_iff]
    simp [h]
  · simp [checked_of_unreadable f h, h]

theorem accept_iff (f : Input →. List Word) (c : Input) (l : List Word) :
    checked f c = Part.some (some l) ↔ Readable c ∧ l ∈ f c := by
  by_cases h : Readable c
  · rw [checked_of_readable f h, Part.eq_some_iff, Part.mem_map_iff]
    simp [h]
  · rw [checked_of_unreadable f h, Part.eq_some_iff, Part.mem_some_iff]
    simp [h]

theorem checked_dom_iff (f : Input →. List Word) (c : Input) :
    (checked f c).Dom ↔ (Readable c → (f c).Dom) := by
  by_cases h : Readable c
  · rw [checked_of_readable f h]
    exact ⟨fun hd _ => hd, fun hd => hd h⟩
  · rw [checked_of_unreadable f h]
    exact ⟨fun _ hr => (h hr).elim, fun _ => trivial⟩

/-- The successful output relation as a partial function in the old format. -/
def answers (g : Input →. Reply) (c : Input) : Part (List Word) :=
  (g c).bind Part.ofOption

theorem partrec_answers {g : Input →. Reply} (hg : Partrec g) : Partrec (answers g) :=
  hg.bind (g := fun _ => Part.ofOption) Computable.snd.ofOption.to₂

theorem mem_answers {g : Input →. Reply} {c : Input} {l : List Word} :
    l ∈ answers g c ↔ g c = Part.some (some l) := by
  simp [answers, Part.mem_bind_iff, Option.mem_def, Part.eq_some_iff]

theorem answers_checked (f : Input →. List Word) {c : Input} (h : Readable c) :
    answers (checked f) c = f c := by
  ext l
  rw [mem_answers, accept_iff, and_iff_right h]

theorem no_answers {g : Input →. Reply} {c : Input} (h : g c = Part.some none) :
    answers g c = Part.none := by
  rw [answers, h, Part.bind_some]
  rfl

/-- The check preserves every correctness domain expressed by `Covers`. -/
theorem covers_checked {f : Input →. List Word}
    {p : ∀ {D : Atlas (Sp ℂ)}, ComplexAtlas D → Prop} (ok : Covers.{u,v} f p) :
    Covers.{u,v} (answers (checked f)) p := by
  intro c K _ rows d w k r v p' q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro route
  rw [answers_checked f (readable_of_represents rep h)]
  exact ok c K rows d w k r v p' q E unitCode invCode rep S h D F t U A B T hv H hq hE route

/-- Both geometric routes share a single program with a terminating rejection
branch on precisely the inputs without an arithmetic decoding. -/
theorem partrec_single_model_checked :
    ∃ g : Input →. Reply, Partrec g ∧ (∀ c, g c = Part.some none ↔ ¬ Readable c) ∧
      Covers.{u,v} (answers g) (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_single_model.{u,v,i}
  exact ⟨checked f,partrec_checked hf,reject_iff f,covers_checked ok⟩

/-- A correctness proof for all chart interpretations specializes to both
geometric routes. In particular the specialization preserves the program. -/
theorem covers_of_interprets {f : Input →. List Word}
    (ok : ∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l) :
    Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro route
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) := by
    rcases route with ⟨L,est⟩ | resolved
    · exact normalStep_of_single_model T _ ⟨L.cover,est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

/-- One witness handles every `Interprets` specification as well as both
geometric routes. Rejection is equivalent to failure of arithmetic decoding. -/
theorem partrec_checked_search :
    ∃ g : Input →. Reply, Partrec g ∧ (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      (∀ c R, Interprets.{u,v} c R → ∃ l, g c = Part.some (some l) ∧ R l) ∧
      Covers.{u,v} (answers g) (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_enumerate.{u,v}
  refine ⟨checked f,partrec_checked hf,?_,?_,covers_checked (covers_of_interprets ok)⟩
  · intro c
    rw [reject_iff, readable_iff]
  · intro c R h
    obtain ⟨l,hl,hR⟩ := ok c R h
    exact ⟨l,(accept_iff f c l).mpr ⟨readable_of_interprets h,hl⟩,hR⟩

/-- With at least one correct interpretation the unique answer satisfies
all correct interpretations of the same input simultaneously. -/
theorem common_answer {g : Input →. Reply}
    (ok : ∀ c R, Interprets.{u,v} c R → ∃ l, g c = Part.some (some l) ∧ R l)
    {c : Input} {P : List Word → Prop} (h : Interprets.{u,v} c P) :
    ∃! l, g c = Part.some (some l) ∧ ∀ R, Interprets.{u,v} c R → R l := by
  obtain ⟨l,hl,_⟩ := ok c P h
  have uniq {m : List Word} (hm : g c = Part.some (some m)) : m = l :=
    Part.mem_unique (mem_answers.mpr hm) (mem_answers.mpr hl)
  refine ⟨l,⟨hl,?_⟩,fun _ hm => uniq hm.1⟩
  intro R hR
  obtain ⟨m,hm,hr⟩ := ok c R hR
  exact uniq hm ▸ hr

/-- Direct drop-in interface when only lists are wanted. Unreadable inputs
have no output. Readable inputs without a geometric interpretation carry no
termination claim. -/
theorem partrec_guarded :
    ∃ f : Input →. List Word, Partrec f ∧ (∀ c, ¬ Readable c → f c = Part.none) ∧
      (∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l) ∧
      Covers.{u,v} f (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨g,hg,reject,accept,cover⟩ := partrec_checked_search.{u,v,i}
  refine ⟨answers g,partrec_answers hg,?_,?_,cover⟩
  · exact fun c hc => no_answers ((reject c).mpr (mt (readable_iff c).mpr hc))
  · intro c R h
    obtain ⟨l,hl,hR⟩ := accept c R h
    exact ⟨l,mem_answers.mpr hl,hR⟩

#print axioms computable_check
#print axioms check_iff_rows
#print axioms check_iff
#print axioms partrec_checked
#print axioms reject_iff
#print axioms accept_iff
#print axioms checked_dom_iff
#print axioms partrec_answers
#print axioms partrec_single_model_checked
#print axioms partrec_checked_search
#print axioms common_answer
#print axioms partrec_guarded
end Positive.Output.PlaceDecodeSearch
end
