import Q474.Arithmetic.SimpleWitness
import Q474.Arithmetic.RawDivision

/-! The exact class report and an ordered stack-encoded simple root
for every full progression. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
universe u

structure PowerData (v : SteppedPower) where
  K : Type u
  [field : Field K]
  [nf : NumberField K]
  a : K
  F : List (List K × K)
  hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤
  ha : IsIntegral ℤ a
  hr : Rational.Relation a v.1
  hf : SeriesRepresents a v.2.2.2.2 F
  hd : 0 < v.2.1
  classes : ∀ r < autoStep v.1 v.2.1,
    (∃ b : ℕ → K, SimpleRepresentation b ∧
      ∀ m, b m ^ v.2.1 = seriesValue F (autoStep v.1 v.2.1 * m + r)) ∨
    (∀ m, (∃ y : K, y ^ v.2.1 = seriesValue F (autoStep v.1 v.2.1 * m + r)) →
      m < cutoff (v.2.2.1.getD r 0) (v.2.2.2.1.getD r 0) + 1)

attribute [instance] PowerData.field PowerData.nf

theorem PowerData.full {v : SteppedPower} (p : PowerData v)
    (r : ℕ) (h : r ∈ (steppedPowerReport v).2.2) :
    ∃ b : ℕ → p.K, SimpleRepresentation b ∧
      ∀ m, b m ^ v.2.1 = seriesValue p.F (autoStep v.1 v.2.1 * m + r) := by
  let M := fun i => cutoff (v.2.2.1.getD i 0) (v.2.2.2.1.getD i 0) + 1
  let test := powerTest v.2.2.2.2 (rawDetect v.1 v.2.1)
  have ht : ∀ n, test n = true ↔ ∃ y : p.K, y ^ v.2.1 = seriesValue p.F n :=
    powerTest_correct p.hf (rawDetect_correct p.hgen p.ha p.hr p.hd)
  change r ∈ (powerCode (autoStep v.1 v.2.1) M test).2 at h
  rw [powerCode, mem_finiteCode_snd, fullResidues, Finset.mem_filter, Finset.mem_range] at h
  exact (power_probe (M := M) ht p.classes r h.1).1 h.2

theorem PowerData.report {v : SteppedPower} (p : PowerData v) (n : ℕ) :
    (n ∈ (steppedPowerReport v).2.1 ∨
      ∃ r ∈ (steppedPowerReport v).2.2, ∃ m : ℕ, n = r + autoStep v.1 v.2.1 * m) ↔
      ∃ y : p.K, y ^ v.2.1 = seriesValue p.F n :=
  steppedPowerReport_correct (bs := v.2.2.1) (cs := v.2.2.2.1)
    p.hgen p.ha p.hr p.hd p.hf p.classes n

theorem PowerData.threshold {v : SteppedPower} (p : PowerData v) (n : ℕ)
    (h : (steppedPowerReport v).1 < n) :
    (∃ y : p.K, y ^ v.2.1 = seriesValue p.F n) ↔
      ∃ r ∈ (steppedPowerReport v).2.2, ∃ m : ℕ, n = r + autoStep v.1 v.2.1 * m :=
  rawReport_threshold (bs := v.2.2.1) (cs := v.2.2.2.1)
    p.hgen p.ha p.hr p.hd (autoStep_spec p.hgen p.hr p.hd).1 p.hf p.classes h

def EncodesRoot {v : SteppedPower} (p : PowerData v) (r : ℕ)
    (code : List (List Code × Code)) : Prop :=
  ∃ s : List (p.K × p.K), SeriesRepresents p.a code (toSeries (simpleTerms s)) ∧
    RootWitness p.F (autoStep v.1 v.2.1) r v.2.1 s

theorem effective_power_report : Eff steppedPowerReport :=
  eff_iff_computable.mpr steppedPowerReport_computable

theorem effective_encoded_roots :
    Can (INPUT v : SteppedPower, ALL p : PowerData.{u} v,
      FIND l : List (List (List Code × Code)),
        List.Forall₂ (EncodesRoot p) (steppedPowerReport v).2.2 l) := by
  eff_intro v p
  let : ERep p.K := fieldRep p.a
  eff_have : fieldOps p.K
  · eff_apply effective_ops p.K p.a
  eff_have : decEqE p.K
  · eff_apply effective_decEq p.K p.a v.1 p.hr
    eff
  eff_have : getE p.a
  · eff_apply effective_read p.K p.a [0] _ (gen p.a)
    eff
  eff_have : enumerate p.K
  · eff_apply effective_enumeration p.K p.a v.1 p.hgen p.hr <;> eff
  eff_have : getE p.F
  · eff_apply effective_read_series p.K p.a v.2.2.2.2 _ p.hf
    eff
  eff_have : getE (steppedPowerReport v)
  · eff_apply effective_power_report v
    eff
  eff_have : getE (autoStep v.1 v.2.1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_apply can_list_choose ℕ (List (List Code × Code)) (EncodesRoot p)
    (steppedPowerReport v).2.2
  · eff
  eff_intro r hr
  eff_obtain s hs := effective_root_witness p.K p.F (autoStep v.1 v.2.1) r v.2.1 (p.full r hr)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (simpleTerms s)
  · unfold simpleTerms
    eff
  eff_have : getE (toSeries (simpleTerms s))
  · eff_apply effective_toSeries p.K _ <;> eff
  eff_obtain cs hcs := effective_write_series p.K p.a (toSeries (simpleTerms s))
  · eff
  eff_use cs
  · eff
  exact ⟨s,hcs,hs⟩

theorem coded_power_roots :
    ∃ f : SteppedPower → Part (List (List (List Code × Code))), Partrec f ∧
      ∀ v (p : PowerData.{u} v), ∃ l ∈ f v,
        List.Forall₂ (EncodesRoot p) (steppedPowerReport v).2.2 l :=
  (can_param_iff_partrec PowerData (fun v p l =>
    List.Forall₂ (EncodesRoot p) (steppedPowerReport v).2.2 l)).mp effective_encoded_roots

end
end Q474.Arithmetic.StackField
