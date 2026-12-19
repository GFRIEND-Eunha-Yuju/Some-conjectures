import PositiveMatrixSound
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

def BoundOK (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
    (coeff : Fin a → qbar) (N : ℕ) : Prop :=
  (NumberField.discr (fieldCodeBase K (List.ofFn coeff))).natAbs ≤ N ∧
  (∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
    ¬ ∀ x ∈ s, x ∈ (finPlace K ι).asIdeal) ∧
  (∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
    ∀ c, ‖ι (eval₂Hom (Int.castRingHom qbar) coeff c)‖ ≤ 1)

theorem can_bound_choice :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), ALL (_ : ∃ x ∈ s, x ≠ 0),
      SOME B : ∀ a : ℕ, (Fin a → qbar) → ℕ,
        ensureE (∀ a coeff, BoundOK K s coeff (B a coeff))
          (INPUT a : ℕ, INPUT coeff : Fin a → qbar, getE (B a coeff))) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ hK s hs
  eff_apply can_choose_spec ℕ (fun a => (Fin a → qbar) → ℕ)
    (fun a f => ∀ coeff, BoundOK K s coeff (f coeff))
    (fun a f => INPUT coeff : Fin a → qbar, getE (f coeff))
  · eff
  eff_intro a
  eff_apply can_choose_spec (Fin a → qbar) (fun _ => ℕ) (fun coeff d => BoundOK K s coeff d)
    (fun _ d => getE d)
  · eff
  eff_intro coeff
  eff_obtain d hd (alg) := can_positive_joint_bound K s hs a coeff
  · eff
  · eff
  · eff
  · eff
  eff_use d
  eff_split
  · eff
  exact hd.2.2

#print axioms can_bound_choice
end
end Positive
