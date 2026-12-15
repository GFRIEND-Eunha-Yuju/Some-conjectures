import PositiveProjectedLift
import PositiveGeoTest
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

theorem matrix_lift (P : Projected qbar (Fin k ⊕ Fin r))
    (H : Fin m → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar)
    (extra : List qbar) (ht : MatrixTest (RingHom.id qbar) P H C) :
    ∃ (a : ℕ) (coeff : Fin a → qbar)
      (P' : Projected (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r))
      (H' : Fin m → Projected (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C' : Fin m → Bool → Fin n → Fin l → Fin l →
        MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ)),
      (∀ t ∈ extra, t ∈ Set.range coeff) ∧
      (∀ x, P'.Holds (eval₂Hom (Int.castRingHom qbar) coeff) x ↔ P.Holds (RingHom.id qbar) x) ∧
      MatrixTest (eval₂Hom (Int.castRingHom qbar) coeff) P' H' C' := by
  obtain ⟨a,coeff,P',H',C',he,hp,hh,hc⟩ :=
    projected_lift (fun _ : Unit => P) H
      (fun t : Fin m × Bool × Fin n × Fin l × Fin l => C t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) extra
  refine ⟨a,coeff,P' (),H',fun i s j t b => C' (i,s,j,t,b),he,hp (),?_⟩
  have h (i : Fin m) (s : Bool) (j : Fin n) (t b : Fin l) (z : Fin k ⊕ Fin m → qbar) :
      (C' (i,s,j,t,b)).eval₂ (eval₂Hom (Int.castRingHom qbar) coeff) z =
      (C i s j t b).eval₂ (RingHom.id qbar) z := by
    have hmap : MvPolynomial.map (eval₂Hom (Int.castRingHom qbar) coeff) (C' (i,s,j,t,b)) =
        C i s j t b := hc (i,s,j,t,b)
    rw [← hmap, eval₂_map, RingHom.id_comp]
  unfold MatrixTest at *
  simp only [hp, hh, h]
  exact ht

#print axioms matrix_lift
end
end Positive
