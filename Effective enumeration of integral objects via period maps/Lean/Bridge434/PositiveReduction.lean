import PositiveSearch
import PositiveStrict
import PositiveLoop
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section

theorem can_reduce_by_program {A B : Type} [Primcodable A] [Primcodable B]
    [ERep A] [ERep B] [StandardCode A] [StandardCode B]
    (φ : A → Part B) (hφ : Partrec φ) :
    Can (INPUT n : ℕ, ALL (valid : Eqns n → Prop) (good : Eqns n → A → Prop)
      (check : Eqns n → Eqns n → A → B → Prop)
      (_ : ∀ f, valid f → ∀ a, good f a → (φ a).Dom)
      (_ : ∀ f, valid f → (points f).Infinite →
        ∃ g, points g ⊂ points f ∧ ∃ a, good f a ∧ ∃ b ∈ φ a, check f g a b)
      (_ : ∀ f g, valid f → points g ⊂ points f →
        ∀ a, good f a → ∀ b ∈ φ a, check f g a b → valid g),
      (INPUT f a, ALL (_ : valid f), semi (good f a)) ⟶ₑ
      (INPUT f g a b, ALL (_ : valid f) (_ : good f a) (_ : b ∈ φ a),
        semi (check f g a b)) ⟶ₑ
      INPUT f, ALL (_ : valid f),
      SOME (g : Eqns n) (l : List (Fin n → qbar)),
        ensureE (valid g ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ points g)
          (getE g ∧ₑ getE l)) := by
  have run := semi_computed_certificate φ hφ
  eff_intro n valid good check dom progress sound hs ht f hf
  let cut := fun f g => points g ⊂ points f ∧ ∃ a, good f a ∧ ∃ b ∈ φ a, check f g a b
  have hstep (u) (h : valid u) : (points u).Finite ∨ ∃ v, cut u v :=
    or_iff_not_imp_left.mpr (progress u h)
  have hok : ∀ u v, valid u → cut u v → valid v ∧ points v ⊂ points u := by
    rintro u v h ⟨hlt,a,ha,b,hb,hc⟩
    exact ⟨sound u v h hlt a ha b hb hc,hlt⟩
  eff_apply can_reduce n valid cut hstep hok f hf
  · eff
  · eff_intro u v hu
    unfold cut
    eff_apply can_semi_and
    · eff
    eff_intro _
    eff_apply run (good u) (check u v) (dom u hu)
    · eff_intro a
      eff_apply hs u a hu <;> eff
    · eff_intro a b ha hb
      eff_apply ht u v a b hu ha hb <;> eff
  · eff

#print axioms can_reduce_by_program
end
end Positive

