import PositiveFieldSearch
import PositiveBoundChoice
open NumberField OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

def ParameterSearch (g : Coeff × EqProjective →. Poly) (R : TargetRule)
    (K : IntermediateField ℚ ℂ) [NumberField K] (B : ∀ a : ℕ, (Fin a → qbar) → ℕ)
    (d : ℕ) {w : ℕ} (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (u v : Eqns k) : Prop :=
  ∃ (a : ℕ) (coeff : Fin a → qbar) (n : ℕ),
    FieldSearch g R (commonField (B a coeff) (n * Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff))))
      d rel src coeff n u v

theorem parameter_sound (g : Coeff × EqProjective →. Poly) (R : TargetRule)
    (hs : RuleSound R) (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
    (B : ∀ a : ℕ, (Fin a → qbar) → ℕ) (hb : ∀ a coeff, BoundOK K s coeff (B a coeff))
    (d : ℕ) {w : ℕ} (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (u v : Eqns k) (ht : ParameterSearch g R K B d rel src u v) :
    GeoTest K s d rel src g u v := by
  obtain ⟨a,coeff,n,r,α,c,hc,h⟩ := ht
  obtain ⟨hd,hl,hi⟩ := hb a coeff
  exact matrix_search_sound K s d rel src g u v coeff (B a coeff) n r hd hl hi α c
    (R _ α c r) (fun q => hs _ α c r q hc) h

theorem semi_parameter_search (g : Coeff × EqProjective →. Poly) (hg : Partrec g)
    (hex : Excludes g) (R : TargetRule) (hs : RuleSound R) :
    Can (RuleTask R ⟶ₑ ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      ALL (B : ∀ a : ℕ, (Fin a → qbar) → ℕ),
      (INPUT a : ℕ, INPUT coeff : Fin a → qbar, getE (B a coeff)) ⟶ₑ
      INPUT d w k : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT u v : Eqns k,
      semi (ParameterSearch g R K B d rel src u v)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  have run := semi_field_search g hg hex R hs
  eff_intro test K _ hK B hB d w k rel src u v
  unfold ParameterSearch
  eff_apply can_semi_exists
  · eff
  eff_intro a
  eff_apply can_semi_exists
  · eff
  eff_intro coeff
  eff_apply can_semi_exists
  · eff
  eff_intro n
  eff_have he : nfData (fieldCodeBase K (List.ofFn coeff))
  · eff
  eff_have hm : nfData (commonField (B a coeff) (n * Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff))))
  · eff_apply common_eff (B a coeff) (n * Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff))) <;> eff
  eff_apply run (commonField (B a coeff) (n * Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff))))
    d w k a n rel src coeff u v
  all_goals eff

#print axioms parameter_sound
#print axioms semi_parameter_search
end
end Positive
