import LiteralGuarded
import LiteralPresentation

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ sp K} [IsProper π] [Smooth π]
    {L : X.Line} {m n : ℕ} {v : Fin m → X.Raw} {w : Fin n → X.Raw}

theorem guarded_height_realizes (hp : (Geometry.canonical π * L).Generates v)
    (hn : L.Generates w) (P : Patch π) (α : K)
    (ps : List (Fin m → Poly)) (p : Fin n → Poly)
    (he : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ P.U →
      (∃ q ∈ ps, ∃ j, (q j).eval (algebraMap K F α) (P.coord y) ≠ 0) ∧
      ∀ q ∈ ps, (∃ j, (q j).eval (algebraMap K F α) (P.coord y) ≠ 0) →
        ∃ c : F, c ≠ 0 ∧ ∀ j, (q j).eval (algebraMap K F α) (P.coord y) = c * y.eval (v j))
    (hw : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ P.U →
      ∃ c : F, c ≠ 0 ∧ ∀ j, (p j).eval (algebraMap K F α) (P.coord y) = c * y.eval (w j)) :
    (rawPresentation π hp hn).Realizes (𝟙 X) P α
      (guardedHeight (ps.map List.ofFn, List.ofFn p)) :=
  ⟨guarded_raw_realizes hp P α ps he, literal_raw_realizes hn P α p hw⟩

#print axioms guarded_height_realizes

end Q478.External
