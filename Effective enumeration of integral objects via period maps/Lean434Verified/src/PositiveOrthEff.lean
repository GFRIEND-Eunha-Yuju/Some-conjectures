import PositiveProjectedCode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe
variable {a k r n m : ℕ}

abbrev OrthIndex (k r n : ℕ) :=
  Fin k ⊕ (Fin r ⊕ Fin n ⊕ Fin n) ⊕ (Fin r ⊕ Fin n ⊕ Fin n)

def orthFormula (F : Type) [Field F] [Algebra qbar F]
    (c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) (j : Fin r) : Prop :=
  ∀ z : OrthIndex k r n → F,
    Projected.formula F c (Sum.elim (fun t => z (.inl t)) (fun t => z (.inr (.inl t)))) →
    Projected.formula F c (Sum.elim (fun t => z (.inl t)) (fun t => z (.inr (.inr t)))) →
    z (.inr (.inl (.inl j))) ≠ z (.inr (.inr (.inl j))) →
    ∑ t, z (.inr (.inl (.inr (.inl t)))) * z (.inr (.inr (.inr (.inr t)))) = 0

theorem orth_transfer (c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) (j : Fin r) :
    orthFormula qbar c j ↔ orthFormula ℂ c j := by
  let i : (OrthIndex k r n → qbar) → OrthIndex k r n → ℂ := fun z t => (z t : ℂ)
  have hp (b : (Fin r ⊕ Fin n ⊕ Fin n) → OrthIndex k r n) :=
    Transfers.projected i c (fun z => Sum.elim (fun t => z (.inl t)) (fun t => z (b t)))
      (fun z => Sum.elim (fun t => z (.inl t)) (fun t => z (b t)))
      (by apply SA.pi; rintro (t|t) <;> exact SA.self.app _)
      (by rintro z (t|t) <;> rfl)
  have hl := hp (fun t => .inr (.inl t))
  have hr := hp (fun t => .inr (.inr t))
  have he : SA ∅ (fun z : OrthIndex k r n → ℂ =>
      z (.inr (.inl (.inl j))) ≠ z (.inr (.inr (.inl j)))) :=
    by apply SA.not; apply SA.eq <;> exact SA.self.app _
  have hs : SA ∅ (fun z : OrthIndex k r n → ℂ =>
      ∑ t, z (.inr (.inl (.inr (.inl t)))) * z (.inr (.inr (.inr (.inr t)))) = 0) := by
    apply SA.eq _ SA.zero
    exact SA.sum fun _ _ => (SA.self.app _).mul (SA.self.app _)
  have ht := (hl.1.and (hr.1.and (he.and hs.not))).not
  simp only [not_and, not_not] at ht
  symm
  refine (sa_forall ht).trans (forall_congr' fun z => ?_)
  refine imp_congr (hl.2 z (sa_tuple_const z)) (imp_congr (hr.2 z (sa_tuple_const z)) ?_)
  refine imp_congr (not_congr (algebraMap qbar ℂ).injective.eq_iff) ?_
  have h : algebraMap qbar ℂ
      (∑ t, z (.inr (.inl (.inr (.inl t)))) * z (.inr (.inr (.inr (.inr t))))) = 0 ↔
      (∑ t, z (.inr (.inl (.inr (.inl t)))) * z (.inr (.inr (.inr (.inr t))))) = 0 :=
    map_eq_zero_iff _ (algebraMap qbar ℂ).injective
  rw [map_sum] at h
  simp only [map_mul] at h
  exact h

@[effect] theorem can_orth_formula :
    Can (INPUT k r n : ℕ, INPUT c : Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      INPUT j : Fin r, getE (orthFormula qbar c j)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k r n c j
  rw [orth_transfer]
  unfold orthFormula OrthIndex
  eff_apply esa.decide
  esa_eff

theorem orth_iff (coeff : Fin a → qbar)
    (H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n)) :
    (∀ x i y u v y' u' v', (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
      (Sum.elim x (Sum.elim y (Sum.elim u v))) →
      (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
      (Sum.elim x (Sum.elim y' (Sum.elim u' v'))) → y ≠ y' → ∑ j, u j * v' j = 0) ↔
    ∀ i j, orthFormula qbar (Projected.specialize coeff (H i)) j := by
  constructor
  · intro h i j z hl hr he
    have e (f : (Fin r ⊕ Fin n ⊕ Fin n) → qbar) :
        Sum.elim (fun t => f (.inl t))
          (Sum.elim (fun t => f (.inr (.inl t))) (fun t => f (.inr (.inr t)))) = f := by
      funext t
      rcases t with t | t | t <;> rfl
    refine h (fun t => z (.inl t)) i (fun t => z (.inr (.inl (.inl t))))
      (fun t => z (.inr (.inl (.inr (.inl t))))) (fun t => z (.inr (.inl (.inr (.inr t)))))
      (fun t => z (.inr (.inr (.inl t)))) (fun t => z (.inr (.inr (.inr (.inl t)))))
      (fun t => z (.inr (.inr (.inr (.inr t))))) ?_ ?_ (fun h => he (congrFun h j))
    · rw [e (fun t => z (.inr (.inl t)))]
      exact (Projected.specialize_iff coeff _ _).mp hl
    · rw [e (fun t => z (.inr (.inr t)))]
      exact (Projected.specialize_iff coeff _ _).mp hr
  · intro h x i y u v y' u' v' hl hr he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    exact h i j (Sum.elim x (Sum.elim (Sum.elim y (Sum.elim u v)) (Sum.elim y' (Sum.elim u' v'))))
      ((Projected.specialize_iff coeff _ _).mpr hl) ((Projected.specialize_iff coeff _ _).mpr hr) hj

theorem can_orth_test :
    Can (INPUT a k r n m : ℕ, INPUT coeff : Fin a → qbar,
      INPUT H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n),
      getE (∀ x i y u v y' u' v', (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y (Sum.elim u v))) →
        (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y' (Sum.elim u' v'))) → y ≠ y' → ∑ j, u j * v' j = 0)) := by
  eff_intro a k r n m coeff H
  rw [orth_iff]
  eff

#print axioms can_orth_test
end
end Positive

