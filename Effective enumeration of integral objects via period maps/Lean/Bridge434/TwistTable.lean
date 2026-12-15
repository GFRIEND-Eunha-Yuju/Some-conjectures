import IntFilterAut
open OAI.NumberTheory.Transcendence.Effective
namespace Q478.External
set_option maxHeartbeats 2400000

def validTwist {n m : ℕ} (one : Fin n) (mul : Fin n → Fin n → Fin n)
    (unit : Fin m) (source : Fin n → Fin m → Prop)
    (join : Fin n → Fin m → Fin m → Fin m → Prop) (z : Fin n → Fin m) : Prop :=
  z one = unit ∧ (∀ i, source i (z i)) ∧ ∀ i j, join i (z i) (z j) (z (mul i j))

theorem can_list_twists :
    Can (INPUT n m : ℕ, INPUT one : Fin n, INPUT mul : Fin n → Fin n → Fin n,
      INPUT unit : Fin m, INPUT source : Fin n → Fin m → Prop,
      INPUT join : Fin n → Fin m → Fin m → Fin m → Prop,
      SOME (r : ℕ) (e : Fin r ≃ Subtype (validTwist one mul unit source join)),
        getE r ∧ₑ getE (fun i => (e i).val)) := by
  eff_intro n m one mul unit source join
  eff_have hv : getE (validTwist one mul unit source join)
  · eff_intro z
    unfold validTwist
    eff
  eff_obtain r e := can_equiv_fin (Subtype (validTwist one mul unit source join))
  · eff
  eff_use r
  eff_use e
  eff_split
  · eff
  · eff

#print axioms can_list_twists
end Q478.External
