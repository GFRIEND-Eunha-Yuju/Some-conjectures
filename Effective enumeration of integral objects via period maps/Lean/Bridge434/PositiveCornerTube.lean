import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Matrix.Norms.Operator
namespace Positive
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4500

variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]

theorem corner_tube (B : Pairing n) (f : (r → ℂ) → Filtration n)
    (hp : ∀ q, ‖q‖ < 1 → (∀ i, q i ≠ 0) → B.Positive (f q))
    (hh : ∀ q, ‖q‖ < 1 → (∀ i, q i ≠ 0) → Horizontal f q) :
    B.Tube (fun _ : r => 1) (f ∘ qexp) := by
  have small (z : r → ℂ) (hz : High 0 z) : ‖qexp z‖ < 1 := by
    simpa using high_iff.mp hz
  have off (z : r → ℂ) (i : r) : qexp z i ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun _ => B.isom_one,fun _ _ => Commute.refl _,
    fun z hz => hp _ (small z hz) (off z),?_,?_⟩
  · intro z hz
    exact (hh _ (small z hz) (off z)).comp (analytic_qexp z)
  · intro z _ i
    have he : qexp (z + Pi.single i 1) = qexp z := by
      apply qexp_eq_iff.mpr
      intro j
      by_cases hj : j = i
      · exact ⟨1, by simp [hj]⟩
      · exact ⟨0, by simp [hj]⟩
    simp only [Function.comp_apply,he,push_one]

theorem corner_tube_coords (B : Pairing n) (f : (r → ℂ) → Filtration n)
    (h : ∀ q, (∀ i, q i ≠ 0 ∧ ‖q i‖ < 1) → B.Positive (f q) ∧ Horizontal f q) :
    B.Tube (fun _ : r => 1) (f ∘ qexp) := by
  have aux (q : r → ℂ) (hq : ‖q‖ < 1) (hn : ∀ i, q i ≠ 0) :=
    h q (fun i => ⟨hn i,(pi_norm_lt_iff zero_lt_one).mp hq i⟩)
  exact corner_tube B f (fun q hq hn => (aux q hq hn).1) (fun q hq hn => (aux q hq hn).2)

#print axioms corner_tube
end Positive
