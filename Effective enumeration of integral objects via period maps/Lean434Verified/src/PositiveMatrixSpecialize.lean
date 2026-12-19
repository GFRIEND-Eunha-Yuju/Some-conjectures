import PositiveGeoTest
import PositiveCoverFormula
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

theorem matrix_specialize (coeff : Fin a → qbar)
    (P : Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r))
    (H : Fin m → Projected.Code (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l →
      MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ)) :
    MatrixTest (eval₂Hom (Int.castRingHom qbar) coeff) (Projected.decode P)
      (fun i => Projected.decode (H i)) C ↔
    (∀ x i y u v, (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y (Sum.elim u v))) → ∑ j, u j * v j = 1) ∧
    (∀ x i y u v y' u' v', (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y (Sum.elim u v))) →
        (Projected.decode (H i)).Holds (eval₂Hom (Int.castRingHom qbar) coeff)
        (Sum.elim x (Sum.elim y' (Sum.elim u' v'))) → y ≠ y' → ∑ j, u j * v' j = 0) ∧
    coverFormula qbar (Projected.specialize coeff P) (fun i => Projected.specialize coeff (H i))
      (fun i s j t b => MvPolynomial.map (eval₂Hom (Int.castRingHom qbar) coeff) (C i s j t b)) := by
  unfold MatrixTest coverFormula
  have h (p : MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ)) (z : Fin k ⊕ Fin m → qbar) :
      aeval z (MvPolynomial.map (eval₂Hom (Int.castRingHom qbar) coeff) p) =
      p.eval₂ (eval₂Hom (Int.castRingHom qbar) coeff) z := by
    change eval₂ (RingHom.id qbar) z _ = _
    rw [eval₂_map, RingHom.id_comp]
  simp only [Projected.specialize_iff, h]

#print axioms matrix_specialize
end
end Positive
