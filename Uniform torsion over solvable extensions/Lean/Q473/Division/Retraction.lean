import Q473.ModelBridge.EndActionGeometry
import Q473.Variety.CM
import Q473.Variety.Points

/-! Poincaré splitting over the geometric base and its integral endomorphism. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge

namespace Q473.Division

variable {K : Type} [Field K]

/-- Regard a test scheme equipped with a geometric structure map as a scheme
over the algebraic closure. -/
abbrev splittingTest {T : Over (Spec (.of K))} (p : T ⟶ geometricSpec K) :
    Over (Spec (.of (AlgebraicClosure K))) :=
  Over.mk p.left

/-- Pullback along a map of test schemes with the induced structure map. -/
def splittingPullback {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K) :
    splittingTest (v ≫ p) ⟶ splittingTest p :=
  Over.homMk v.left rfl

/-- Two group morphisms in opposite directions over the algebraic closure,
expressed on the same test schemes as `GeometricEndFamily`. -/
structure GeometricSplittingMaps (A : AbelianVariety K)
    (B : AbelianVariety (AlgebraicClosure K)) where
  forward : ∀ (T : Over (Spec (.of K))) (p : T ⟶ geometricSpec K),
    B.sections (splittingTest p) →+ A.sections T
  backward : ∀ (T : Over (Spec (.of K))) (p : T ⟶ geometricSpec K),
    A.sections T →+ B.sections (splittingTest p)
  forward_natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : B.sections (splittingTest p)),
    forward S (v ≫ p) (B.restrict (splittingPullback v p) x) = A.restrict v (forward T p x)
  backward_natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : A.sections T),
    backward S (v ≫ p) (A.restrict v x) = B.restrict (splittingPullback v p) (backward T p x)

variable {A : AbelianVariety K} {B : AbelianVariety (AlgebraicClosure K)}

/-- The composite respects every pullback by the two naturality identities. -/
def GeometricSplittingMaps.composite (m : GeometricSplittingMaps A B) :
    GeometricEndFamily A where
  app T p := (m.forward T p).comp (m.backward T p)
  natural v p x := by
    change m.forward _ (v ≫ p) (m.backward _ (v ≫ p) (A.restrict v x)) =
      A.restrict v (m.forward _ p (m.backward _ p x))
    rw [m.backward_natural, m.forward_natural]

theorem GeometricSplittingMaps.comp_mem (m : GeometricSplittingMaps A B) :
    ((m.forward (geometricSpec K) (𝟙 _)).comp (m.backward (geometricSpec K) (𝟙 _)) :
      AddMonoid.End A.Points) ∈ geometricEndRing A :=
  ⟨m.composite, rfl⟩

/-- The geometric splitting input for a nonzero represented map from a simple
CM variety. The forward morphism realizes the given map on geometric points,
and the reverse morphism is a left inverse up to a positive integer. -/
def PoincareSplitting (A : AbelianVariety K) : Prop :=
  ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
    ∃ (n : ℕ) (m : GeometricSplittingMaps A B), 0 < n ∧
      m.forward (geometricSpec K) (𝟙 _) = f ∧
      ∀ x, m.backward (geometricSpec K) (𝟙 _) (f x) = n • x

/-- The cleared projector belongs to the integral geometric endomorphism
ring, before passing to rational endomorphisms or any torsion level. -/
theorem PoincareSplitting.retract (hsplit : PoincareSplitting A)
    (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
    (hB : SimpleCM B) (hrep : RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f) (hf : f ≠ 0) :
    ∃ (n : ℕ) (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K))),
      0 < n ∧ (∀ x, r (f x) = n • x) ∧
      (f.comp r : AddMonoid.End A.Points) ∈ geometricEndRing A := by
  obtain ⟨n, m, hn, hforward, hbackward⟩ := hsplit B f hB hrep hf
  refine ⟨n, m.backward (geometricSpec K) (𝟙 _), hn, hbackward, ?_⟩
  rw [← hforward]
  exact m.comp_mem

end Q473.Division
