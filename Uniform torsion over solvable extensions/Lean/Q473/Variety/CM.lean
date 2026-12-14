import Q473.Variety.Basic

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Q473.Variety

variable {K : Type} [Field K]

abbrev CMBasePoint (K : Type) [Field K] : Over (Spec (.of K)) :=
  Over.mk (𝟙 (Spec (.of K)))

/-- A homomorphism on points represented by an actual morphism of schemes. -/
def RepresentedHom {L : Type} [Field L] (B : AbelianVariety L)
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K))
    (f : B.sections (CMBasePoint L) →+ A.sections (Over.mk s)) : Prop :=
  ∃ u : B.obj.left ⟶ A.obj.left, u ≫ A.obj.hom = B.obj.hom ≫ s ∧
    ∀ x : B.sections (CMBasePoint L),
      (show Over.mk s ⟶ A.obj from f x).left =
        (show CMBasePoint L ⟶ B.obj from x).left ≫ u

/-- Simplicity over an algebraically closed field, tested by images of smaller varieties. -/
def SimpleOverClosure (B : AbelianVariety K) : Prop :=
  0 < B.dim ∧ ∀ C : AbelianVariety K, C.dim < B.dim →
    ∀ f : C.sections (CMBasePoint K) →+ B.sections (CMBasePoint K),
      RepresentedHom C B (𝟙 _) f → f = 0

/-- The commuting independent endomorphism criterion for CM in characteristic zero. -/
def SimpleCM (B : AbelianVariety K) : Prop :=
  SimpleOverClosure B ∧
    ∃ e : Fin (2 * B.dim) → AddMonoid.End (B.sections (CMBasePoint K)),
      (∀ i, RepresentedHom B B (𝟙 _) (e i)) ∧
      (∀ i j, Commute (e i) (e j)) ∧ LinearIndependent ℤ e

def NoGeometricCMFactor (A : AbelianVariety K) : Prop :=
  ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
    ∀ f : B.sections (CMBasePoint (AlgebraicClosure K)) →+
      A.sections (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K))))),
      RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f = 0

end Q473.Variety
