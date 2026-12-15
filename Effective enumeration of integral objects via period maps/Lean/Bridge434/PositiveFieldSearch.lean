import PositiveMatrixSound
import PositivePrimitive
import HermiteEff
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

abbrev TargetRule := ∀ (M : IntermediateField ℚ ℂ) [NumberField M],
  M → Coeff → ℕ → EqProjective → Prop

def RuleSound (R : TargetRule) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff) (r : ℕ) (q : EqProjective),
    c.Represents α → R M α c r q → AdmissibleTarget M α c q r

def RuleTask (R : TargetRule) : ETask :=
  ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
    INPUT α : M, INPUT c : Coeff, ALL (_ : c.Represents α), INPUT r : ℕ,
    INPUT q : EqProjective, semi (R M α c r q)

def FieldSearch (g : Coeff × EqProjective →. Poly) (R : TargetRule)
    (M : IntermediateField ℚ ℂ) [NumberField M] (d : ℕ) {w : ℕ}
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code) (coeff : Fin a → qbar)
    (n : ℕ) (u v : Eqns k) : Prop :=
  ∃ (r : ℕ) (α : M) (c : Coeff), c.Represents α ∧
    MatrixSearch g d rel src coeff n r u v (inclQbar M α) c (R M α c r)

theorem semi_field_search (g : Coeff × EqProjective →. Poly) (hg : Partrec g)
    (hex : Excludes g) (R : TargetRule) (hs : RuleSound R) :
    Can (RuleTask R ⟶ₑ ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT d w k a n : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT coeff : Fin a → qbar,
      INPUT u v : Eqns k, semi (FieldSearch g R M d rel src coeff n u v)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  have run := semi_matrix_search g hg
  unfold RuleTask
  eff_intro test M _ hM d w k a n rel src coeff u v
  unfold FieldSearch
  eff_apply can_semi_exists
  · eff
  eff_intro r
  eff_apply can_semi_exists
  · eff
  eff_intro α
  eff_apply can_semi_exists
  · eff
  eff_intro c
  eff_apply can_semi_and
  · eff
  eff_intro hc
  have dom : ∀ q, R M α c r q → (g (c,q)).Dom := by
    intro q hq
    obtain ⟨p,hp,_⟩ := hex M α c q r (hs M α c r q hc hq)
    exact Part.dom_iff_mem.mpr ⟨p,hp⟩
  eff_apply run d w k r a n rel src coeff u v (inclQbar M α) c (R M α c r) dom
  all_goals eff

#print axioms semi_field_search
end
end Positive


