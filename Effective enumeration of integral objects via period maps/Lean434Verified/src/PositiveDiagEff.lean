import PositiveProjectedCode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe
variable {a k r n m : ℕ}

def diagFormula (F : Type) [Field F] [Algebra qbar F]
    (c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) : Prop :=
  ∀ z, Projected.formula F c z →
    ∑ j, z (.inr (.inr (.inl j))) * z (.inr (.inr (.inr j))) = 1

theorem diag_transfer (c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) :
    diagFormula qbar c ↔ diagFormula ℂ c := by
  let i : ((Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n) → qbar) →
      (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n) → ℂ := fun z j => (z j : ℂ)
  have hp := Transfers.projected i c id id SA.self (fun _ _ => rfl)
  have hs : SA ∅ (fun z : (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n) → ℂ =>
      ∑ j, z (.inr (.inr (.inl j))) * z (.inr (.inr (.inr j))) = 1) := by
    apply SA.eq _ SA.one
    exact SA.sum fun _ _ => (SA.self.app _).mul (SA.self.app _)
  have ht : SA ∅ (fun z => Projected.formula ℂ c z →
      ∑ j, z (.inr (.inr (.inl j))) * z (.inr (.inr (.inr j))) = 1) := by
    simpa only [id_eq, not_and, not_not] using (hp.1.and hs.not).not
  symm
  refine (sa_forall ht).trans (forall_congr' fun z => ?_)
  refine imp_congr (hp.2 z (sa_tuple_const z)) ?_
  have h : algebraMap qbar ℂ (∑ j, z (.inr (.inr (.inl j))) * z (.inr (.inr (.inr j)))) =
      algebraMap qbar ℂ 1 ↔ (∑ j, z (.inr (.inr (.inl j))) * z (.inr (.inr (.inr j)))) = 1 :=
    (algebraMap qbar ℂ).injective.eq_iff
  rw [map_sum, map_one] at h
  simp only [map_mul] at h
  exact h

@[effect] theorem can_diag_formula :
    Can (INPUT k r n : ℕ, INPUT c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      getE (diagFormula qbar c)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k r n c
  rw [diag_transfer]
  unfold diagFormula
  eff_apply esa.decide
  esa_eff

theorem diag_iff (coeff : Fin a → qbar)
    (H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) :
    (∀ x i y u v, (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
      (Sum.elim x (Sum.elim y (Sum.elim u v))) → ∑ j, u j * v j = 1) ↔
    ∀ i, diagFormula qbar (Projected.specialize coeff (H i)) := by
  constructor
  · intro h i z hz
    have e : Sum.elim (fun j => z (.inl j)) (Sum.elim (fun j => z (.inr (.inl j)))
        (Sum.elim (fun j => z (.inr (.inr (.inl j)))) (fun j => z (.inr (.inr (.inr j)))))) = z := by
      funext j
      rcases j with j | j | j | j <;> rfl
    apply h (fun j => z (.inl j)) i (fun j => z (.inr (.inl j)))
    rw [e]
    exact (Projected.specialize_iff coeff _ z).mp hz
  · intro h x i y u v hz
    exact h i _ ((Projected.specialize_iff coeff _ _).mpr hz)

theorem can_diag_test :
    Can (INPUT a k r n m : ℕ, INPUT coeff : Fin a → qbar,
      INPUT H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      getE (∀ x i y u v, (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y (Sum.elim u v))) → ∑ j, u j * v j = 1)) := by
  eff_intro a k r n m coeff H
  rw [diag_iff]
  eff

#print axioms can_diag_test
end
end Positive
