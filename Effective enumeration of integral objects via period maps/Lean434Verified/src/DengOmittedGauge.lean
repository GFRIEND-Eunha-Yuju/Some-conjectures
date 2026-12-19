import HiggsGeneralSNC

/-! # A genuinely omitted direction does not occur in the correcting gauge

This is invariance under *arbitrary* displacement of a logarithm coordinate,
not just under integral deck translations.  Both the primary character and
the nilpotent correction are used; vanishing of the character weight alone
would not suffice. -/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Classical TensorProduct
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc
namespace Higgs.Plucker.GeneralSNC
open Unipotent
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
local instance (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Algebra ℚ (Module.End ℂ W) := Algebra.compHom _ (algebraMap ℚ ℂ)
variable {T : Fin n → Module.End ℂ B} {z w : Cn n} {i : Fin n}

theorem orderedGauge_eq_of_log_zero (hu : ∀ j, IsNilpotent (T j - 1))
    (hi : monodromyLog (T i) = 0) (he : ∀ j, j ≠ i → z j = w j)
    (L : List (Fin n)) (v : B) : orderedGauge hu z L v = orderedGauge hu w L v := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [orderedGauge,LinearEquiv.trans_apply,ih]
    by_cases hj : j = i
    · subst j
      change IsNilpotent.exp ((z i / Unipotent.turn) • monodromyLog (T i)) _ =
        IsNilpotent.exp ((w i / Unipotent.turn) • monodromyLog (T i)) _
      rw [hi,smul_zero,smul_zero]
    · rw [he j hj]

variable [FiniteDimensional ℂ B]
    (hc : ∀ j k, Commute (T j) (T k)) (hs : ∀ χ : Character T, ∀ j, ‖χ.val j‖ = 1)

include hs in
theorem invisible_character (hi : T i = 1) (χ : Character T) :
    weight (χ.val i) = 0 ∧ monodromyLog (unip hc χ i) = 0 := by
  have hn : ¬(0 < weight (χ.val i) ∨ monodromyLog (unip hc χ i) ≠ 0) :=
    fun h => ((nontrivial_iff hc hs i).mpr ⟨χ,h⟩) hi
  exact ⟨le_antisymm (le_of_not_gt (fun h => hn (.inl h))) (weight_range _).1,
    not_ne_iff.mp (fun h => hn (.inr h))⟩

theorem blockGauge_eq_of_identity (hi : T i = 1) (he : ∀ j, j ≠ i → z j = w j)
    (χ : Character T) (A : Finset (Fin n)) (v : block T χ) :
    blockGauge hc hs χ A z v = blockGauge hc hs χ A w v := by
  obtain ⟨hχ,hl⟩ := invisible_character hc hs hi χ
  have heq : scalar A χ.val z = scalar A χ.val w := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [hχ]
    · rw [he j hj]
  rw [blockGauge_apply,blockGauge_apply,heq]
  exact congrArg (fun x => scalar A χ.val w • x) (orderedGauge_eq_of_log_zero
    (fun j => unip_nil hc χ j (char_ne hs χ j)) hl he A.toList v)

theorem fullGauge_eq_of_identity (hi : T i = 1) (he : ∀ j, j ≠ i → z j = w j)
    (A : Finset (Fin n)) : fullGauge hc hs A z = fullGauge hc hs A w := by
  apply LinearEquiv.ext
  intro v
  simp only [fullGauge,LinearEquiv.trans_apply]
  apply congrArg (assemble hc)
  funext χ
  exact blockGauge_eq_of_identity hc hs hi he χ A _

#print axioms orderedGauge_eq_of_log_zero
#print axioms invisible_character
#print axioms blockGauge_eq_of_identity
#print axioms fullGauge_eq_of_identity
end Higgs.Plucker.GeneralSNC
end Positive.Active
end
