import PositiveArrowFormula
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

open MvPolynomial

def arrowEval {F : Type} [Field F] (x : Fin k → F) (z : Fin d → F) (p : ZeroJoin.Code) :=
  eval₂ (eval₂Hom (algebraMap ℤ F) x) z (unpack k d p)

theorem eval_read_poly {F R : Type} [Field F] [CommRing R] (l : Fin k → R)
    (f : R →+* F) (z : Fin d → F) (p : ZeroJoin.Code) :
    eval₂ f z (readPoly l d p) = arrowEval (fun i => f (l i)) z p := by
  unfold readPoly arrowEval
  rw [eval₂_map]
  have he : f.comp (eval₂Hom (algebraMap ℤ R) l) =
      eval₂Hom (algebraMap ℤ F) (fun i => f (l i)) := by
    ext i <;> simp
  rw [he]

def AllSources (a : Fin w → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (x : Fin k → qbar) (pred : (Fin k → qbar) → Prop) : Prop :=
  ∀ z : Fin d → qbar, (∀ j, arrowEval x z (a j) = 0) →
    pred (fun j => arrowEval x z (q j))

theorem all_sources_iff (a : Fin w → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (a j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (q j)))
    (y : Spec (CommRingCat.of qbar) ⟶ D.U) (pred : (Fin k → qbar) → Prop) :
    AllSources (d := d) a q (coordinates T y) pred ↔
    ∀ x, OrbitChart.Rel (D := D) x y → pred (coordinates T x) := by
  rw [forall_arrow_formula T y hq pred,← ha]
  simp only [eval_read_poly]
  rfl

#print axioms all_sources_iff
end
end Positive
