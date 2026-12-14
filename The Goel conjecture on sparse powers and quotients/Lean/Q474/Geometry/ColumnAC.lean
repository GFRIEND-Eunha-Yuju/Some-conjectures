import Q474.Geometry.ColumnReflect
import Q474.Counter.LabelSupport
import Q474.Geometry.TupleAt
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolicFinite

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K] {U : SchFT K} {n a b c d : ℕ} {κ : Fin n → Type}

def columnAC (T P : AP K) (t : U ⟶ T.obj) (j : U ⟶ P.obj) (l : ℕ)
    (r : Fin a → MvPolynomial (Fin P.n) K) (s : Fin b → MvPolynomial (Fin P.n) K)
    (v : Fin c → MvPolynomial (Fin P.n) K) (w : Fin d → MvPolynomial (Fin P.n) K)
    (p : ∀ i, κ i → MvPolynomial (Fin T.n) K) : Prop :=
  EveryAC K fun _ _ _ ρ => ∀ x : U.pt (Sp.pt ρ),
    columnTest l (fun i => (r i).eval₂ ρ (P.atPt (j.pt x).1))
      (fun i => (s i).eval₂ ρ (P.atPt (j.pt x).1))
      (fun i => (v i).eval₂ ρ (P.atPt (j.pt x).1))
      (fun i => (w i).eval₂ ρ (P.atPt (j.pt x).1))
      (fun i u => (p i u).eval₂ ρ (T.atPt (t.pt x).1))

set_option maxHeartbeats 3000000 in
theorem semi_columnAC :
    Can (EFIELD K, ESCH K U, INPUT (T P : AP K) (t : U ⟶ T.obj) (j : U ⟶ P.obj)
      (l n a b c d : ℕ) (r : Fin a → MvPolynomial (Fin P.n) K)
      (s : Fin b → MvPolynomial (Fin P.n) K) (v : Fin c → MvPolynomial (Fin P.n) K)
      (w : Fin d → MvPolynomial (Fin P.n) K),
      ALL (κ : Fin n → Type) [∀ i, ERep (κ i)], listAll (∀ i, κ i) ⟶ₑ
      INPUT (p : ∀ i, κ i → MvPolynomial (Fin T.n) K),
      semi (columnAC T P t j l r s v w p)) := by
  eff_intro' K U T P t j l n a b c d r s v w κ p
  unfold columnAC columnTest
  simp only [← isUnit_iff_ne_zero]
  eff

end
end Q474.Geometry
