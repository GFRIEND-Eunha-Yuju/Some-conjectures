import TestPower60Tie

/-! # Minimising the whole reduced jump, without perturbing the point ideal

At the same rational time we keep a minimal subset of the jumping primes.
No one of them can be deleted while retaining the given property. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S : Scheme.{0}} {A : RationalWeilDivisor S} {M R : WeilDivisor S} {v : ℚ}

lemma tighten (win : window A M R v) (P : WeilDivisor S → Prop) (yes : P R)
    (no : ¬ P (rounded A M v)) :
    ∃ Q : WeilDivisor S, (∀ F, Q F ≤ R F) ∧ window A M Q v ∧ P Q ∧
      (∃ E, ties A M Q v E = 1) ∧
      ∀ E, ties A M Q v E = 1 → ¬ P (Q - Finsupp.single E 1) := by
  classical
  let good (k : ℕ) := ∃ Q : WeilDivisor S, (∀ F, Q F ≤ R F) ∧ window A M Q v ∧
    P Q ∧ (ties A M Q v).support.card = k
  have ex : ∃ k, good k := ⟨_,R,fun _ ↦ le_rfl,win,yes,rfl⟩
  obtain ⟨Q,le,w,ok,size⟩ := Nat.find_spec ex
  refine ⟨Q,le,w,ok,?_,?_⟩
  · by_contra! h
    have eq : Q = rounded A M v := by
      apply sub_eq_zero.mp
      ext E
      exact ((tie_spec w E).1.resolve_right (h E))
    exact no (eq ▸ ok)
  intro E hE hp
  let U : WeilDivisor S := Q - Finsupp.single E 1
  have wU : window A M U v := by
    intro F
    by_cases h : E = F
    · subst F
      have he := (tie_spec w E).2.1.mp hE
      rw [show U E = Q E - 1 by simp [U],Int.cast_sub,Int.cast_one]
      constructor <;> linarith
    · rw [show U F = Q F by simp [U,h]]
      exact w F
  have bd := Nat.find_min' ex (show good (ties A M U v).support.card from
    ⟨U,fun F ↦ (drop_le Q E F).trans (le F),wU,hp,rfl⟩)
  rw [← size] at bd
  apply bd.not_gt
  apply Finset.card_lt_card
  have hn : E ∉ (ties A M U v).support := by
    rw [Finsupp.notMem_support_iff]
    unfold ties at hE ⊢
    simp only [Finsupp.sub_apply] at hE ⊢
    rw [show U E = Q E - 1 by simp [U]]
    omega
  constructor
  · intro F hf
    have ne : E ≠ F := fun e ↦ hn (e.symm ▸ hf)
    simpa [ties,U,ne] using hf
  · exact fun h ↦ hn (h (Finsupp.mem_support_iff.mpr (by rw [hE]; norm_num)))

#print axioms tighten
end Q478.Power60
