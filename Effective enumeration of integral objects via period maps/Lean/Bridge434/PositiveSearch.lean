import PositiveFinite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section

theorem semi_computed_certificate {A B : Type} [Primcodable A] [Primcodable B]
    [ERep A] [ERep B] [StandardCode A] [StandardCode B]
    (φ : A → Part B) (hφ : Partrec φ) :
    Can (ALL (good : A → Prop) (check : A → B → Prop)
      (_ : ∀ a, good a → (φ a).Dom),
      (INPUT a, semi (good a)) ⟶ₑ
      (INPUT a b, ALL (_ : good a) (_ : b ∈ φ a), semi (check a b)) ⟶ₑ
      semi (∃ a, good a ∧ ∃ b ∈ φ a, check a b)) := by
  have run : Can (INPUT a, ALL (_ : (φ a).Dom), FIND b, b ∈ φ a) :=
    (can_param_iff_partrec (fun a => (φ a).Dom) (fun a _ b => b ∈ φ a)).mpr
      ⟨φ,hφ,fun a ha => ⟨(φ a).get ha,Part.get_mem ha,Part.get_mem ha⟩⟩
  eff_intro good check dom ok test
  eff_apply can_semi_exists
  · eff_apply StandardCode.can_enum
  eff_intro a
  eff_apply can_semi_and
  · eff_apply ok a
    eff
  eff_intro ha
  eff_obtain b hb := run a (dom a ha)
  · eff
  eff_semi_via check a b
  · eff_apply test a b ha hb <;> eff
  constructor
  · intro hc
    exact ⟨b,hb,hc⟩
  · rintro ⟨c,hc,h⟩
    rwa [Part.mem_unique hb hc]

#print axioms semi_computed_certificate
end
end Positive
