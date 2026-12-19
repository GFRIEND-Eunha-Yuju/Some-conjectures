import PositiveProjected
import AlgebraicOracle
import PositiveTransfersEq

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

namespace Projected
variable {R I : Type} [CommRing R]

abbrev Code (R I : Type) [CommRing R] :=
  Σ n : ℕ, List (MvPolynomial (I ⊕ Fin n) R)

def decode (c : Code R I) : Projected R I := ⟨c.1, c.2⟩

def encode (P : Projected R I) : Code R I := ⟨P.count, P.equations⟩

@[simp] theorem decode_encode (P : Projected R I) : decode (encode P) = P := rfl
@[simp] theorem encode_decode (c : Code R I) : encode (decode c) = c := rfl

theorem can_enum_code :
    Can (ALL (R I : Type) [CommRing R] [ERep R] [ERep I],
      enumerate R ⟶ₑ enumerate I ⟶ₑ enumerate (Code R I)) := by
  unfold Code MvPolynomial
  eff

def formula (F : Type) [Field F] [Algebra qbar F] (c : Code qbar I) (x : I → F) : Prop :=
  ∃ z : Fin c.1 → F, ∀ p ∈ c.2, aeval (Sum.elim x z) p = 0

theorem formula_iff (c : Code qbar I) (x : I → qbar) :
    formula qbar c x ↔ (decode c).Holds (RingHom.id qbar) x := Iff.rfl

def specialize {a : ℕ} (coeff : Fin a → qbar) (c : Code (MvPolynomial (Fin a) ℤ) I) :
    Code qbar I :=
  ⟨c.1, c.2.map fun p => MvPolynomial.map (eval₂Hom (Int.castRingHom qbar) coeff) p⟩

theorem specialize_iff {a : ℕ} (coeff : Fin a → qbar)
    (c : Code (MvPolynomial (Fin a) ℤ) I) (x : I → qbar) :
    formula qbar (specialize coeff c) x ↔
      (decode c).Holds (eval₂Hom (Int.castRingHom qbar) coeff) x := by
  rw [formula_iff]
  unfold Holds decode specialize
  simp only [List.forall_mem_map, eval₂_map, RingHom.id_comp]

@[effect] theorem can_specialize :
    Can (ALL (I : Type) [ERep I], INPUT a : ℕ, INPUT coeff : Fin a → qbar,
      INPUT c : Code (MvPolynomial (Fin a) ℤ) I, getE (specialize coeff c)) := by
  letI := Q478.External.enum_algebraic
  unfold specialize
  eff

end Projected

@[effect] theorem esa_projected [ESABase] :
    Can (ECODE D, ALL (I : Type) [ERep I],
      ALL f : D → I → ℂ, (INPUT j, esa (fun x => f x j)) ⟶ₑ
      INPUT c : Projected.Code qbar I, esa (fun x => Projected.formula ℂ c (f x))) := by
  eff_intro D _ I _ f hf c
  unfold Projected.formula
  esa_eff

theorem Transfers.projected {X Y I : Type} [SACoord X] (i : Y → X)
    (c : Projected.Code qbar I) (f : X → I → ℂ) (g : Y → I → qbar)
    (hf : SA ∅ f) (hg : ∀ y j, f (i y) j = (g y j : ℂ)) :
    Transfers i (fun x => Projected.formula ℂ c (f x))
      (fun y => Projected.formula qbar c (g y)) := by
  refine (Transfers.equations (Transfers.extend i) c.2
    (fun t => Sum.elim (f t.1) t.2) (fun t => Sum.elim (g t.1) t.2) ?_ ?_).ex
  · apply SA.pi
    rintro (j|j)
    · exact (hf.comp SA.self.fst).app j
    · exact SA.self.snd.app j
  · rintro t (j|j)
    · exact hg t.1 j
    · rfl

#print axioms Projected.can_enum_code
#print axioms Projected.can_specialize
#print axioms Projected.specialize_iff
#print axioms esa_projected
#print axioms Transfers.projected
end
end Positive

