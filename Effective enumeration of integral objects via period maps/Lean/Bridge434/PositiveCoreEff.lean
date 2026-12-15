import PositiveCoreTest
import AlgebraicOracle
import PositiveTransfersEq

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe
variable {k d w : ℕ}

def arrowPolynomial (k d : ℕ) (c : ZeroJoin.Code) :
    MvPolynomial (Fin k ⊕ Fin d) qbar :=
  eval₂Hom (eval₂Hom (Int.castRingHom _) (fun i => X (Sum.inl i)))
    (fun j => X (Sum.inr j)) (ZeroJoin.unpack k d c)

private theorem eval_arrow_flat {F : Type} [Field F] (x : Fin k → F) (z : Fin d → F)
    (φ : MvPolynomial (Fin k ⊕ Fin d) F →+* F)
    (hx : ∀ a : Fin k, φ (X (Sum.inl a)) = x a)
    (hz : ∀ b : Fin d, φ (X (Sum.inr b)) = z b)
    (p : MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ)) :
    φ (eval₂Hom (eval₂Hom (Int.castRingHom (MvPolynomial (Fin k ⊕ Fin d) F))
      (fun a : Fin k => X (Sum.inl a))) (fun b : Fin d => X (Sum.inr b)) p) =
      eval₂ (eval₂Hom (algebraMap ℤ F) x) z p := by
  have e : φ.comp (eval₂Hom (Int.castRingHom (MvPolynomial (Fin k ⊕ Fin d) F))
      (fun a : Fin k => X (Sum.inl a))) = eval₂Hom (algebraMap ℤ F) x := by
    ext a <;> simp [hx]
  rw [map_eval₂Hom, e, funext hz] <;> rfl

theorem arrowPolynomial_eval (x : Fin k → qbar) (z : Fin d → qbar) (c : ZeroJoin.Code) :
    aeval (Sum.elim x z) (arrowPolynomial k d c) = arrowEval x z c := by
  refine eval_arrow_flat x z (eval₂Hom (RingHom.id qbar) (Sum.elim x z)) ?_ ?_
    (ZeroJoin.unpack k d c)
  · intro a
    simp
  · intro b
    simp

theorem Transfers.implication {X Y : Type} [SACoord X] {i : Y → X}
    {p r : X → Prop} {q s : Y → Prop} (hp : Transfers i p q) (hr : Transfers i r s) :
    Transfers i (fun x => p x → r x) (fun y => q y → s y) := by
  exact ⟨hp.1.imp hr.1, fun y hy => imp_congr (hp.2 y hy) (hr.2 y hy)⟩

def coreFormula (F : Type) [Field F] [Algebra qbar F]
    (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar) (u v : Eqns k) : Prop :=
  ∀ y : Fin k → F, (∀ p ∈ u, aeval y p = 0) →
    (∀ z : Fin d → F, (∀ p ∈ rel, aeval (Sum.elim y z) p = 0) →
      ∀ p ∈ u, aeval (fun j => aeval (Sum.elim y z) (src j)) p = 0) →
    ∀ p ∈ v, aeval y p = 0

theorem coreFormula_transfer (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar) (u v : Eqns k) :
    coreFormula qbar rel src u v ↔ coreFormula ℂ rel src u v := by
  let i : (Fin k → qbar) → Fin k → ℂ := fun y j => (y j : ℂ)
  let f : (Fin k → ℂ) × (Fin d → ℂ) → (Fin k ⊕ Fin d) → ℂ :=
    fun t => Sum.elim t.1 t.2
  let g : (Fin k → qbar) × (Fin d → qbar) → (Fin k ⊕ Fin d) → qbar :=
    fun t => Sum.elim t.1 t.2
  have hf : SA ∅ f := by
    apply SA.pi
    rintro (a|b)
    · exact SA.self.fst.app a
    · exact SA.self.snd.app b
  have hg : ∀ t j, f (Transfers.extend i t) j = (g t j : ℂ) := by
    rintro t (a|b) <;> rfl
  have hs := Transfers.equations (Transfers.extend i) u
    (fun t j => aeval (f t) (src j)) (fun t j => aeval (g t) (src j))
    (SA.pi fun j => sa_aeval (src j) hf) (by
      intro t j
      rw [funext (hg t)]
      exact (map_eval₂Hom (algebraMap qbar qbar) (g t) (algebraMap qbar ℂ) (src j)).symm)
  have ha := ((Transfers.equations (Transfers.extend i) rel f g hf hg).implication hs).all
  have hy (l : Eqns k) := Transfers.equations i l id id SA.self (fun _ _ => rfl)
  have ht := (hy u).implication (ha.implication (hy v))
  symm
  exact (sa_forall ht.1).trans (forall_congr' fun y => ht.2 y (sa_tuple_const y))

theorem coreFormula_iff (d : ℕ) (rel : Fin w → ZeroJoin.Code)
    (src : Fin k → ZeroJoin.Code) (u v : Eqns k) :
    CoreTest d rel src u v ↔ coreFormula qbar
      (List.ofFn fun j => arrowPolynomial k d (rel j))
      (fun j => arrowPolynomial k d (src j)) u v := by
  have h (y : Fin k → qbar) (z : Fin d → qbar) :
      (∀ p ∈ List.ofFn (fun j => arrowPolynomial k d (rel j)), aeval (Sum.elim y z) p = 0) ↔
        ∀ j, arrowEval y z (rel j) = 0 := by
    constructor
    · intro H j
      rw [← arrowPolynomial_eval]
      exact H _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    · intro H p hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      rw [arrowPolynomial_eval]
      exact H j
  simp only [CoreTest, AllSources, points, Set.mem_setOf_eq, coreFormula, h, arrowPolynomial_eval]

theorem can_coreFormula :
    Can (INPUT k d : ℕ, INPUT rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar),
      INPUT src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar,
      INPUT u v : Eqns k, getE (coreFormula qbar rel src u v)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k d rel src u v
  rw [coreFormula_transfer]
  unfold coreFormula
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_arrowPolynomial :
    Can (INPUT k d : ℕ, INPUT c : ZeroJoin.Code, getE (arrowPolynomial k d c)) := by
  letI := Q478.External.enum_algebraic
  unfold arrowPolynomial
  eff

theorem can_core_test :
    Can (INPUT d w k : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT u v : Eqns k, getE (CoreTest d rel src u v)) := by
  eff_intro d w k rel src u v
  rw [coreFormula_iff]
  eff_apply can_coreFormula
  all_goals eff

#print axioms can_core_test
end
end Positive



