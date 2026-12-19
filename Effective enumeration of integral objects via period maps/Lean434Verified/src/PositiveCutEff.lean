import PositiveCoreEff
import PositiveProjectedCode

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe
variable {k d w r : ℕ}

def cutSources (F : Type) [Field F] [Algebra qbar F]
    (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar)
    (P : Projected.Code qbar (Fin k ⊕ Fin r)) (y : Fin k → F) (z : Fin r → F) : Prop :=
  ∀ a : Fin d → F, (∀ p ∈ rel, aeval (Sum.elim y a) p = 0) →
    Projected.formula F P (Sum.elim (fun j => aeval (Sum.elim y a) (src j)) z)

def cutProjected (F : Type) [Field F] [Algebra qbar F]
    (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar)
    (P : Projected.Code qbar (Fin k ⊕ Fin r)) (u v : Eqns k)
    (good : Projected.Code qbar (Fin r)) : Prop :=
  ∀ y : Fin k → F, (∀ p ∈ u, aeval y p = 0) → ¬ (∀ p ∈ v, aeval y p = 0) →
    ∃ z : Fin r → F, Projected.formula F good z ∧ cutSources F rel src P y z

theorem transfer_cutSources (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar)
    (P : Projected.Code qbar (Fin k ⊕ Fin r)) :
    Transfers (Transfers.extend (ι := Fin r) (fun y : Fin k → qbar => fun j => (y j : ℂ)))
      (fun t => cutSources ℂ rel src P t.1 t.2)
      (fun t => cutSources qbar rel src P t.1 t.2) := by
  let i := Transfers.extend (ι := Fin r) (fun y : Fin k → qbar => fun j => (y j : ℂ))
  let f : ((Fin k → ℂ) × (Fin r → ℂ)) × (Fin d → ℂ) → (Fin k ⊕ Fin d) → ℂ :=
    fun t => Sum.elim t.1.1 t.2
  let g : ((Fin k → qbar) × (Fin r → qbar)) × (Fin d → qbar) → (Fin k ⊕ Fin d) → qbar :=
    fun t => Sum.elim t.1.1 t.2
  have hf : SA ∅ f := by
    apply SA.pi
    rintro (a|b)
    · exact SA.self.fst.fst.app a
    · exact SA.self.snd.app b
  have hg : ∀ t j, f (Transfers.extend i t) j = (g t j : ℂ) := by
    rintro t (a|b) <;> rfl
  have hp := Transfers.projected (Transfers.extend (ι := Fin d) i) P
    (fun t => Sum.elim (fun j => aeval (f t) (src j)) t.1.2)
    (fun t => Sum.elim (fun j => aeval (g t) (src j)) t.1.2) (by
      apply SA.pi
      rintro (a|b)
      · exact sa_aeval (src a) hf
      · exact SA.self.fst.snd.app b) (by
      rintro t (a|b)
      · change aeval (f (Transfers.extend i t)) (src a) = ((aeval (g t) (src a) : qbar) : ℂ)
        rw [funext (hg t)]
        exact (map_eval₂Hom (algebraMap qbar qbar) (g t) (algebraMap qbar ℂ) (src a)).symm
      · rfl)
  exact ((Transfers.equations (Transfers.extend i) rel f g hf hg).implication hp).all

theorem cutProjected_transfer (rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar))
    (src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar)
    (P : Projected.Code qbar (Fin k ⊕ Fin r)) (u v : Eqns k)
    (good : Projected.Code qbar (Fin r)) :
    cutProjected qbar rel src P u v good ↔ cutProjected ℂ rel src P u v good := by
  let i : (Fin k → qbar) → Fin k → ℂ := fun y j => (y j : ℂ)
  have hz := Transfers.projected (Transfers.extend (ι := Fin r) i) good
    Prod.snd Prod.snd SA.self.snd (fun _ _ => rfl)
  have he := (hz.conj (transfer_cutSources rel src P)).ex
  have hy (l : Eqns k) := Transfers.equations i l id id SA.self (fun _ _ => rfl)
  have ht := (hy u).implication ((hy v).neg.implication he)
  symm
  exact (sa_forall ht.1).trans (forall_congr' fun y => ht.2 y (sa_tuple_const y))

theorem cutProjected_iff (d : ℕ) (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (P : Projected.Code qbar (Fin k ⊕ Fin r)) (u v : Eqns k)
    (good : Projected.Code qbar (Fin r)) :
    CutFormula d rel src (Projected.decode P) (RingHom.id qbar) u v
      ((Projected.decode good).Holds (RingHom.id qbar)) ↔
    cutProjected qbar (List.ofFn fun j => arrowPolynomial k d (rel j))
      (fun j => arrowPolynomial k d (src j)) P u v good := by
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
  simp only [CutFormula, AllSources, points, Set.mem_setOf_eq, cutProjected, cutSources,
    Projected.formula_iff, h, arrowPolynomial_eval]

theorem can_cutProjected :
    Can (INPUT k d r : ℕ, INPUT rel : List (MvPolynomial (Fin k ⊕ Fin d) qbar),
      INPUT src : Fin k → MvPolynomial (Fin k ⊕ Fin d) qbar,
      INPUT P : Projected.Code qbar (Fin k ⊕ Fin r), INPUT u v : Eqns k,
      INPUT good : Projected.Code qbar (Fin r), getE (cutProjected qbar rel src P u v good)) := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  eff_intro k d r rel src P u v good
  rw [cutProjected_transfer]
  unfold cutProjected cutSources
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_cut_formula :
    Can (INPUT d w k r : ℕ, INPUT rel : Fin w → ZeroJoin.Code,
      INPUT src : Fin k → ZeroJoin.Code, INPUT P : Projected.Code qbar (Fin k ⊕ Fin r),
      INPUT u v : Eqns k, INPUT good : Projected.Code qbar (Fin r),
      getE (CutFormula d rel src (Projected.decode P) (RingHom.id qbar) u v
        ((Projected.decode good).Holds (RingHom.id qbar)))) := by
  eff_intro d w k r rel src P u v good
  rw [cutProjected_iff]
  eff_apply can_cutProjected
  all_goals eff

#print axioms can_cut_formula
end
end Positive

