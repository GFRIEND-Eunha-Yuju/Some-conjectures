import Mathlib
namespace Positive
open MvPolynomial
set_option maxHeartbeats 2200000

structure Projected (R I : Type) [CommRing R] where
  count : ℕ
  equations : List (MvPolynomial (I ⊕ Fin count) R)

variable {R I F : Type} [CommRing R] [Field F]
def Projected.Holds (P : Projected R I) (f : R →+* F) (x : I → F) : Prop :=
  ∃ z : Fin P.count → F, ∀ p ∈ P.equations, p.eval₂ f (Sum.elim x z) = 0

theorem Projected.transport (P : Projected R I) (f : R →+* F)
    (σ : F →+* F) (h : σ.comp f = f) {x : I → F} (hx : P.Holds f x) :
    P.Holds f (fun i => σ (x i)) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨fun i => σ (z i), ?_⟩
  intro p hp
  have he : σ (p.eval₂ f (Sum.elim x z)) =
      p.eval₂ (σ.comp f) (fun i => σ (Sum.elim x z i)) := map_eval₂Hom f _ σ p
  have eq : (fun i => σ (Sum.elim x z i)) =
      Sum.elim (fun i => σ (x i)) (fun i => σ (z i)) := by funext i; cases i <;> rfl
  rw [hz p hp,map_zero,h,eq] at he
  exact he.symm

theorem map_elim {A B : Type} (σ : F →+* F) (x : A → F) (y : B → F) :
    (fun i => σ (Sum.elim x y i)) = Sum.elim (fun i => σ (x i)) (fun i => σ (y i)) := by
  funext i
  cases i <;> rfl

#print axioms Projected.transport
end Positive
