import PositiveShrink
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section

theorem can_reduce :
    Can (INPUT n : ℕ, ALL (valid : Eqns n → Prop)
      (cut : Eqns n → Eqns n → Prop)
      (_ : ∀ f, valid f → (points f).Finite ∨ ∃ g, cut f g)
      (_ : ∀ f g, valid f → cut f g → valid g ∧ points g ⊂ points f),
      (INPUT f g, ALL (_ : valid f), semi (cut f g)) ⟶ₑ
      INPUT f, ALL (_ : valid f),
      SOME (g : Eqns n) (l : List (Fin n → qbar)),
        ensureE (valid g ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ points g)
          (getE g ∧ₑ getE l)) := by
  letI := enum_algebraic
  eff_intro n valid cut step sound test
  eff_rec ih on f hf => rank f using rank_wf n
  eff_or ht : (points f).Finite | hp : ∃ g, cut f g
  · exact step f hf
  · eff_apply semi_finite n f <;> eff
  · eff_apply can_semi_exists
    · eff
    · eff_intro g
      eff_apply test f g hf <;> eff
  · eff_obtain l hl := ZeroTable.can_zero_table n f ht
    · eff
    · eff
    eff_use f
    eff_use l
    eff_split
    · eff
    exact ⟨hf,hl⟩
  · eff_obtain g hg : FIND g, cut f g
    · eff_search
      · exact hp
      · eff
      · eff_intro g
        eff_apply test f g hf <;> eff
    obtain ⟨hv,hs⟩ := sound f g hf hg
    eff_apply ih g hv (rank_lt hs) <;> eff

#print axioms can_reduce
end
end Positive

