import AlgebraicOracle
import OAI.NumberTheory.Transcendence.Geo.SA.Points

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem sa_qe : Geo.SA.QE := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  exact DNF.assemblyStepQE

attribute [local instance] sa_qe

variable {ι κ : Type} [Finite ι] [Finite κ]

theorem sa_tuple_const (a : ι → qbar) : SA.Const ∅ (fun i => (a i : ℂ)) := by
  exact SA.pi fun i => SA.complex_alg (mem_algebraicClosure_iff.mp (a i).property)

theorem sa_exists {p : (ι → ℂ) → Prop} (hp : SA ∅ p) :
    (∃ x, p x) ↔ ∃ y : ι → qbar, p (fun i => (y i : ℂ)) := by
  constructor
  · intro h
    obtain ⟨x, hx, hc⟩ := SA.point hp h
    exact ⟨fun i => ⟨x i, mem_algebraicClosure_iff.mpr
      (SA.const_complex_empty_iff.mp (hc.app i))⟩, hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, hy⟩

theorem sa_forall {p : (ι → ℂ) → Prop} (hp : SA ∅ p) :
    (∀ x, p x) ↔ ∀ y : ι → qbar, p (fun i => (y i : ℂ)) := by
  constructor
  · exact fun h _ => h _
  · intro h x
    by_contra hx
    obtain ⟨y, hy⟩ := (sa_exists (p := fun x => ¬ p x) hp.not).mp ⟨x, hx⟩
    exact hy (h y)

theorem sa_forall_exists {p : (ι → ℂ) × (κ → ℂ) → Prop} (hp : SA ∅ p) :
    (∀ x, ∃ y, p (x, y)) ↔ ∀ a : ι → qbar, ∃ b : κ → qbar,
      p ((fun i => (a i : ℂ)), (fun j => (b j : ℂ))) := by
  rw [sa_forall (p := fun x => ∃ y, p (x, y)) (SA.ex hp)]
  apply forall_congr'
  intro a
  have ha := sa_tuple_const a
  exact sa_exists (p := fun y => p ((fun i => (a i : ℂ)), y)) (hp.comp ((SA.const ha).prod_mk SA.self))

theorem sa_exists_forall {p : (ι → ℂ) × (κ → ℂ) → Prop} (hp : SA ∅ p) :
    (∃ x, ∀ y, p (x, y)) ↔ ∃ a : ι → qbar, ∀ b : κ → qbar,
      p ((fun i => (a i : ℂ)), (fun j => (b j : ℂ))) := by
  rw [sa_exists (p := fun x => ∀ y, p (x, y)) (SA.all hp)]
  apply exists_congr
  intro a
  have ha := sa_tuple_const a
  exact sa_forall (p := fun y => p ((fun i => (a i : ℂ)), y)) (hp.comp ((SA.const ha).prod_mk SA.self))

#print axioms sa_exists
#print axioms sa_forall
#print axioms sa_forall_exists
#print axioms sa_exists_forall
end Positive

