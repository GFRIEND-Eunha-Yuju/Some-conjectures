import Q474.Decision.ExactPower
import Q474.Decision.FieldAlgorithm

namespace Q474.Decision.FieldCode

def exactOutput (rel : List Rational.Code) (basis : List Code) (d w : ℕ)
    (b c : ℕ → ℕ) (input : List (List Code × Code)) : List ℕ × List ℕ :=
  powerOutput w b c input (detect rel basis d)

def exactThreshold (rel : List Rational.Code) (basis : List Code) (d w : ℕ)
    (b c : ℕ → ℕ) (input : List (List Code × Code)) : ℕ :=
  let M := fun r => cutoff (b r) (c r) + 1
  finiteThreshold w (probeFinite w M (powerTest input (detect rel basis d))) M

section Uniform

variable {α : Type*} [Primcodable α] {rel : α → List Rational.Code} {basis : α → List Code}
  {d w : α → ℕ} {b c : α → ℕ → ℕ} {input : α → List (List Code × Code)}

theorem detect_computable (hr : Computable rel) (hbasis : Computable basis) (hd : Computable d) :
    Computable₂ (fun x => detect (rel x) (basis x) (d x)) := by
  have hz : Computable (fun t : α × Code => (rel t.1, basis t.1, d t.1)) :=
    (hr.pair (hbasis.pair hd)).comp Computable.fst
  have hh := detect_primrec.to_comp.comp hz Computable.snd
  exact Computable₂.mk (hh.of_eq fun _ => rfl)

theorem exactOutput_computable (hr : Computable rel) (hbasis : Computable basis)
    (hd : Computable d) (hw : Computable w) (hb : Computable₂ b) (hc : Computable₂ c)
    (hi : Computable input) :
    Computable (fun x => exactOutput (rel x) (basis x) (d x) (w x) (b x) (c x) (input x)) :=
  powerOutput_computable hw hb hc hi (detect_computable hr hbasis hd)

theorem exactThreshold_computable (hr : Computable rel) (hbasis : Computable basis)
    (hd : Computable d) (hw : Computable w) (hb : Computable₂ b) (hc : Computable₂ c)
    (hi : Computable input) :
    Computable (fun x => exactThreshold (rel x) (basis x) (d x) (w x) (b x) (c x) (input x)) :=
  finiteThreshold_computable hw
    (probeFinite_computable hw (cutoff_succ_computable hb hc)
      (powerTest_computable hi (detect_computable hr hbasis hd))) (cutoff_succ_computable hb hc)

end Uniform

/-- Relation, dual basis, exponent, period, two lists of scaled bounds, series. -/
abbrev PowerInput := List Rational.Code × List Code × ℕ × ℕ × List ℕ × List ℕ × List (List Code × Code)

/-- Use the supplied coefficients for each residue, defaulting missing entries to zero. -/
def exactReport (u : PowerInput) : ℕ × List ℕ × List ℕ :=
  let b := fun r => u.2.2.2.2.1.getD r 0
  let c := fun r => u.2.2.2.2.2.1.getD r 0
  (exactThreshold u.1 u.2.1 u.2.2.1 u.2.2.2.1 b c u.2.2.2.2.2.2,
    exactOutput u.1 u.2.1 u.2.2.1 u.2.2.2.1 b c u.2.2.2.2.2.2)

theorem exactReport_computable : Computable exactReport := by
  have hr : Computable (fun u : PowerInput => u.1) := Computable.fst
  have ht : Computable (fun u : PowerInput => u.2) := Computable.snd
  have hbasis := Computable.fst.comp ht
  have hd := Computable.fst.comp (Computable.snd.comp ht)
  have hdata := Computable.snd.comp (Computable.snd.comp ht)
  have hw := Computable.fst.comp hdata
  have hbounds := Computable.snd.comp hdata
  have hb : Computable₂ (fun (u : PowerInput) (r : ℕ) => u.2.2.2.2.1.getD r 0) :=
    Computable₂.mk ((Primrec.list_getD 0).to_comp.comp
      ((Computable.fst.comp hbounds).comp Computable.fst) Computable.snd)
  have hc : Computable₂ (fun (u : PowerInput) (r : ℕ) => u.2.2.2.2.2.1.getD r 0) :=
    Computable₂.mk ((Primrec.list_getD 0).to_comp.comp
      ((Computable.fst.comp (Computable.snd.comp hbounds)).comp Computable.fst) Computable.snd)
  have hi := Computable.snd.comp (Computable.snd.comp hbounds)
  exact (exactThreshold_computable hr hbasis hd hw hb hc hi).pair
    (exactOutput_computable hr hbasis hd hw hb hc hi)

variable {rel : List Rational.Code} {basis : List Code} {d w : ℕ}
  {b c : ℕ → ℕ} {input : List (List Code × Code)}

theorem exactOutput_le_threshold {n : ℕ} (hn : n ∈ (exactOutput rel basis d w b c input).1) :
    n ≤ exactThreshold rel basis d w b c input := by
  let test := powerTest input (detect rel basis d)
  let f := probeFinite w (fun r => cutoff (b r) (c r) + 1) test
  exact ((mem_finiteCode_fst (w := w) (N := exactThreshold rel basis d w b c input)
    (f := f) (test := test) n).mp hn).1

variable {K : Type*} [Field K] [NumberField K] {a : K} {terms : List (List K × K)}
  (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (ha : IsIntegral ℤ a)
  (hr : Rational.Relation a rel)
  (hbasis : List.Forall₂ (Represents a) basis (List.ofFn (traceDualPower a hgen)))
  (hd : 0 < d) (hw : 0 < w) (hi : SeriesRepresents a input terms)
  (hclasses : ∀ r, r < w →
    (∃ root : ℕ → K, Q474.Arithmetic.SimpleRepresentation root ∧
      ∀ m, root m ^ d = seriesValue terms (w * m + r)) ∨
    (∀ m, (∃ y : K, y ^ d = seriesValue terms (w * m + r)) →
      m < cutoff (b r) (c r) + 1))

include hgen ha hr hbasis hd hw hi hclasses

theorem exactOutput_correct (n : ℕ) :
    (n ∈ (exactOutput rel basis d w b c input).1 ∨
      ∃ r ∈ (exactOutput rel basis d w b c input).2, ∃ m : ℕ, n = r + w * m) ↔
    ∃ y : K, y ^ d = seriesValue terms n :=
  powerOutput_correct hw hi (detect_correct hgen ha hr hbasis hd) hclasses n

theorem exactThreshold_correct {n : ℕ} (hn : exactThreshold rel basis d w b c input < n) :
    (∃ y : K, y ^ d = seriesValue terms n) ↔
    ∃ r ∈ (exactOutput rel basis d w b c input).2, ∃ m : ℕ, n = r + w * m := by
  rw [← exactOutput_correct hgen ha hr hbasis hd hw hi hclasses n]
  exact ⟨fun h => h.resolve_left (fun he => hn.not_ge (exactOutput_le_threshold he)), Or.inr⟩

end Q474.Decision.FieldCode
