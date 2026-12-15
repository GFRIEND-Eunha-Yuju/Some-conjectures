import PositiveSAPoly

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

theorem projection_iff {n m : ℕ} (l : List (MvPolynomial (Fin n ⊕ Fin m) qbar)) :
    (∀ x : Fin n → qbar, ∃ y : Fin m → qbar, ∀ p ∈ l, aeval (Sum.elim x y) p = 0) ↔
    (∀ x : Fin n → ℂ, ∃ y : Fin m → ℂ, ∀ p ∈ l, aeval (Sum.elim x y) p = 0) := by
  have hf : SA ∅ (fun z : (Fin n → ℂ) × (Fin m → ℂ) => Sum.elim z.1 z.2) := by
    apply SA.pi
    rintro (i|j)
    · exact SA.self.fst.app i
    · exact SA.self.snd.app j
  have hp : SA ∅ (fun z : (Fin n → ℂ) × (Fin m → ℂ) =>
      ∀ p ∈ l, aeval (Sum.elim z.1 z.2) p = 0) := by
    induction l with
    | nil =>
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
      exact SA.prop_const
    | cons p l ih =>
      simp only [List.forall_mem_cons]
      exact ((sa_aeval p hf).eq SA.zero).and ih
  symm
  refine (sa_forall_exists hp).trans ?_
  apply forall_congr'
  intro x
  apply exists_congr
  intro y
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  have e : Sum.elim (fun i => (x i : ℂ)) (fun j => (y j : ℂ)) =
      (fun i => ((Sum.elim x y i : qbar) : ℂ)) := by
    funext i
    cases i <;> rfl
  have he : algebraMap qbar ℂ (aeval (Sum.elim x y) p) =
      aeval (Sum.elim (fun i => (x i : ℂ)) (fun j => (y j : ℂ))) p := by
    rw [e]
    exact map_eval₂Hom (algebraMap qbar qbar) (Sum.elim x y) (algebraMap qbar ℂ) p
  change aeval (Sum.elim (fun i => (x i : ℂ)) (fun j => (y j : ℂ))) p = 0 ↔
    aeval (Sum.elim x y) p = 0
  rw [← he, map_eq_zero_iff _ (algebraMap qbar ℂ).injective]

#print axioms projection_iff
end Positive

