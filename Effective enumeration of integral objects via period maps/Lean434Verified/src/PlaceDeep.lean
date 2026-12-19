import PlaceSyntax
import DeepRegularSearch

/-!
# A single checked search on finite input for the deep comparison criterion

`run` factors through the total arithmetic parser. Only a well-formed fixed
point of the parser can reach the underlying search. Rejection, divergence
and success with an empty list are separate outcomes. Every successful list
uses canonical scalar names and has distinct decoded packets. For genuine
chart interpretations the list indexes the eligible isomorphism classes.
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
namespace Positive.Output.PlaceDeep
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax
open Active Positive.PathGeneration

/-- Compare packets by their decoded entries, including the ordered arrows. -/
def finish (l : List Word) : List Word := (l.map canon).dedup

theorem computable_finish : Computable finish := by
  apply eff_iff_computable.mp
  have hc := eff_iff_computable.mpr computable_canonList
  eff_intro l
  unfold finish
  eff

/-- No decoded packet is lost, even on lists outside the chart promise. -/
theorem mem_finish (l : List Word) (w : Word) :
    w ∈ finish l ↔ canon w = w ∧ ∃ z ∈ l, PlaceCodes.read z = PlaceCodes.read w := by
  rw [finish,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨canon_idem z,z,hz,(read_canon z).symm⟩
  · rintro ⟨hw,z,hz,he⟩
    exact ⟨z,hz,((canon_eq_iff z w).mpr he).trans hw⟩

structure Normal (l : List Word) : Prop where
  distinct : l.Nodup
  names : ∀ w ∈ l, Named w ∧ canon w = w

theorem normal_finish (l : List Word) : Normal (finish l) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro w hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hw)
  exact ⟨named_canon _,canon_idem _⟩

theorem Normal.packets {l : List Word} (h : Normal l) : (l.map PlaceCodes.read).Nodup := by
  apply h.distinct.map_on
  intro w hw z hz he
  exact (h.names w hw).2.symm.trans (((canon_eq_iff w z).mpr he).trans (h.names z hz).2)

theorem Normal.fixed {l : List Word} (h : Normal l) : finish l = l := by
  have e : l.map canon = l := by
    rw [List.map_congr_left (g := id) (fun w hw => (h.names w hw).2), List.map_id]
  rw [finish,e,h.distinct.dedup]

theorem normal_iff (l : List Word) : Normal l ↔ finish l = l :=
  ⟨Normal.fixed,fun h => h ▸ normal_finish l⟩

/-- Raw search, called at the unique prepared input on the positive branch. -/
def core (f : Input →. List Word) (c : Input) : Part (List Word) :=
  (f (prepare c)).map finish

def run (f : Input →. List Word) : Input →. Reply := checked (core f)

variable {f : Input →. List Word}

theorem partrec_run (hf : Partrec f) : Partrec (run f) :=
  partrec_checked ((hf.comp computable_prepare).map (computable_finish.comp Computable.snd).to₂)

theorem run_parse (f : Input →. List Word) (c : Input) :
    run f c = match PlaceSyntax.parse c with
      | none => Part.some none
      | some z => ((f z).map finish).map Option.some := by
  unfold run
  by_cases hc : Readable c
  · rw [checked_of_readable _ hc]
    simp only [PlaceSyntax.parse,ite_eq_left hc,core]
  · rw [checked_of_unreadable _ hc]
    simp only [PlaceSyntax.parse,ite_eq_right hc]

theorem run_congr (f : Input →. List Word) {a b : Input}
    (h : PlaceSyntax.parse a = PlaceSyntax.parse b) : run f a = run f b := by
  rw [run_parse f a,run_parse f b,h]

theorem run_prepare (f : Input →. List Word) (c : Input) : run f (prepare c) = run f c := by
  apply run_congr
  simp only [PlaceSyntax.parse,readable_prepare,prepare_idem]

theorem parsed_fixed {c z : Input} (hz : PlaceSyntax.parse c = some z) :
    WellFormed z ∧ PlaceSyntax.parse z = some z := by
  obtain ⟨rfl,hw⟩ := (parse_some c z).mp hz
  exact ⟨hw,(parse_some _ _).mpr ⟨(prepare_idem c).symm,hw⟩⟩

theorem run_reject (f : Input →. List Word) (c : Input) :
    run f c = Part.some none ↔ ¬ Decodes c := by
  rw [run,reject_iff,readable_iff]

theorem run_accept (f : Input →. List Word) (c : Input) (l : List Word) :
    run f c = Part.some (some l) ↔
      ∃ z, PlaceSyntax.parse c = some z ∧ ∃ m ∈ f z, finish m = l := by
  rw [run,accept_iff,readable_iff,core,Part.mem_map_iff]
  constructor
  · rintro ⟨h,hm⟩
    exact ⟨_,(parse_some _ _).mpr ⟨rfl,(wellFormed_prepare c).mpr h⟩,hm⟩
  · rintro ⟨z,hz,hm⟩
    obtain ⟨rfl,hw⟩ := (parse_some c z).mp hz
    exact ⟨(wellFormed_prepare c).mp hw,hm⟩

theorem run_dom (f : Input →. List Word) (c : Input) :
    (run f c).Dom ↔ (Decodes c → (f (prepare c)).Dom) := by
  rw [run,checked_dom_iff,readable_iff]
  exact Iff.rfl

theorem run_diverges (f : Input →. List Word) (c : Input) :
    run f c = Part.none ↔ Decodes c ∧ f (prepare c) = Part.none := by
  rw [Part.eq_none_iff',run_dom,not_imp,Part.eq_none_iff']

theorem run_success {c : Input} {l : List Word} (h : run f c = Part.some (some l)) :
    Normal l ∧ count (answers (run f)) c = Part.some l.length := by
  obtain ⟨_,_,m,_,rfl⟩ := (run_accept f c l).mp h
  have hn := normal_finish m
  refine ⟨hn,Part.eq_some_iff.mpr ?_⟩
  exact (Part.mem_map_iff tally).mpr ⟨_,mem_answers.mpr h,by rw [tally,hn.distinct.dedup]⟩

/-- For a genuine interpretation, canonicalization already preserves the
index of each class. Deduplication then acts as the identity. -/
theorem finish_correct {c : Input} {R : List Word → Prop} (h : Interprets.{u,v} c R)
    {l : List Word} (hl : R l) : finish l = l.map canon ∧ R (finish l) := by
  cases h with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    have he := exactList_canon hl
    rw [finish,he.distinct.dedup]
    exact ⟨rfl,he⟩

/-- Correctness of the inner algorithm need only be proved on fixed points. -/
theorem run_correct (ok : ∀ c R, Interprets.{u,v} c R → ∃ m ∈ f c, R m)
    (c : Input) (R : List Word → Prop) (h : Interprets.{u,v} c R) :
    ∃ l, run f c = Part.some (some l) ∧ R l := by
  obtain ⟨z,hz,hi⟩ := (parse_spec c R).mp h
  obtain ⟨m,hm,hr⟩ := ok z R hi
  exact ⟨_,(run_accept f c _).mpr ⟨z,hz,m,hm,rfl⟩,(finish_correct hi hr).2⟩

/-- The common enumerator handles the deep route using either the converted
sheet estimate or the independent resolution criterion. -/
theorem covers_deep_of_interprets {f : Input →. List Word}
    (ok : ∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l) :
    Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.DeepEstimate) ∨ TheoremSix.Input J) := by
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
    · exact normalStep_of_sheet_estimate T _ ⟨L.cover,L.cover.sheetEstimate_of_deep est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

/-- One partial-recursive program checks the arithmetic parser, prepares its
fixed-point representative, invokes the deep search and canonicalizes its
output. Rejection is exact. On every interpreted input the answer preserves
the represented exact list, has distinct decoded packets, and its count is the
number of represented classes. -/
theorem partrec_deep_prepared :
    ∃ g : Input →. Reply, Partrec g ∧
      (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      (∀ c R, Interprets.{u,v} c R →
        ∃ l, g c = Part.some (some l) ∧ R l ∧ Normal l ∧
          count (answers g) c = Part.some l.length) ∧
      Covers.{u,v} (answers g) (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.DeepEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := PlaceRaw.partrec_enumerate.{u,v}
  let g := run f
  have hg : Partrec g := partrec_run hf
  have answer (c : Input) (R : List Word → Prop) (h : Interprets.{u,v} c R) :
      ∃ l, g c = Part.some (some l) ∧ R l ∧ Normal l ∧
        count (answers g) c = Part.some l.length := by
    obtain ⟨l,hl,hr⟩ := run_correct ok c R h
    obtain ⟨hn,hcount⟩ := run_success hl
    exact ⟨l,hl,hr,hn,hcount⟩
  have okg : ∀ c R, Interprets.{u,v} c R → ∃ l ∈ answers g c, R l := by
    intro c R h
    obtain ⟨l,hl,hr,_,_⟩ := answer c R h
    exact ⟨l,mem_answers.mpr hl,hr⟩
  refine ⟨g,hg,?_,answer,covers_deep_of_interprets okg⟩
  intro c
  exact run_reject f c

#print axioms finish_correct
#print axioms run_reject
#print axioms run_accept
#print axioms run_diverges
#print axioms partrec_deep_prepared
