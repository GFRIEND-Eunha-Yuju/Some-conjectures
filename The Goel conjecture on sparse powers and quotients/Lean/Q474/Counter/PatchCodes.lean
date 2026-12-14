import Q474.Counter.PatchPrimeCut
import OAI.NumberTheory.Transcendence.Effective.StandardCode

open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Counter

theorem can_graph_rate :
    Can (INPUT u : GraphFamily × ℕ, ALL _ : ∃ d, familyGraphRate u = Part.some d,
      FIND d, familyGraphRate u = Part.some d) := by
  apply can_iff_partrec.mpr
  refine ⟨familyGraphRate,familyGraphRate_partrec,?_⟩
  rintro u ⟨d,hd⟩
  exact ⟨d,Part.eq_some_iff.mp hd,hd⟩

theorem can_graph_cut :
    Can (INPUT u : GraphRequest, ALL _ : ∃ N, familyGraphCut u = Part.some N,
      FIND N, familyGraphCut u = Part.some N) := by
  apply can_iff_partrec.mpr
  refine ⟨familyGraphCut,familyGraphCut_partrec,?_⟩
  rintro u ⟨N,hN⟩
  exact ⟨N,Part.eq_some_iff.mp hN,hN⟩

def patchInstruction (q : List Rational.Code) : FieldCode.Code :=
  atGenerator (q.map rationalInstruction)

theorem patchInstruction_eff : Eff patchInstruction := by
  have h : Primrec₂ (fun (_ : List Rational.Code) q => rationalInstruction q) :=
    Primrec₂.mk (rationalInstruction_primrec.comp Primrec.snd)
  exact eff_iff_computable.mpr (atGenerator_primrec.comp (Primrec.list_map Primrec.id h)).to_comp

theorem patchInstruction_spec {K : Type} [Field K] [NumberField K]
    (a : K) (q : List Rational.Code) :
    Represents a (patchInstruction q) (Rational.eval a q) := by
  apply atGenerator_represents
  induction q with
  | nil => exact .nil
  | cons b q ih => exact .cons (rationalInstruction_represents a b) ih

private theorem reverse_codes {K : Type} [Field K] {a : K} {ps : List FieldCode.Code} {xs : List K}
    (h : List.Forall₂ (fun x p => Represents a p x) xs ps) : List.Forall₂ (Represents a) ps xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem effective_patch_codes :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (xs : List K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      FIND ps : List FieldCode.Code, List.Forall₂ (Represents a) ps xs) := by
  eff_intro' K a rel xs hgen hr
  eff_obtain qs hqs := effective_value_cover K a rel xs hgen hr
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain ps hps := can_list_choose K FieldCode.Code (fun x p => Represents a p x) xs
  · eff
  · eff_intro x hx
    have hex : ∃ q, x = Rational.eval a q := by
      obtain ⟨q,_,hq⟩ := hqs x hx
      exact ⟨q,hq⟩
    eff_obtain q hq := can_search (List Rational.Code) (fun q => x = Rational.eval a q) hex
    · eff
    · eff_intro q
      eff_apply can_semi_of_decide
      eff_have : getE (Rational.eval a q)
      · eff_apply effective_rational_eval K a q <;> eff
      eff
    eff_use patchInstruction q
    · eff_apply patchInstruction_eff q
      eff
    rw [hq]
    exact patchInstruction_spec a q
  eff_use ps
  · eff
  exact reverse_codes hps

end Q474.Counter



