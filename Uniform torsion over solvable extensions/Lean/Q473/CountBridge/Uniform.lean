import Q473.CountBridge.Strata
import Q473.CountBridge.CoefficientOpen

/-! # Counting points over all extensions of bounded degree -/

open AlgebraicGeometry CategoryTheory Q473.Height

namespace Q473.CountBridge
universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

noncomputable def modelOfUniversalPolynomial
    {y : Y ⟶ ptSpec k} (e : ℕ)
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of (ParameterRing k e))}
    (rep : WeilRepresentation (Spec.algebraMap (ParameterRing k e) (RootRing k e))
      (Spec.algebraMap k (ParameterRing k e)) y w) :
    PolynomialWeilFamily y e where
  B := Spec (CommRingCat.of (ParameterRing k e))
  A := Spec (CommRingCat.of (RootRing k e))
  W := W
  cover := Spec.algebraMap (ParameterRing k e) (RootRing k e)
  ground := Spec.algebraMap k (ParameterRing k e)
  family := w
  represent := rep
  specialize := fun f hm hs hd => specialize_openMonic f hm hs hd

/-- The base is the explicit principal open in the affine coefficient space.
The only input here is representability and geometric eligibility of its
Weil restriction, including finite dimension of the base and fibres. -/
def HasEligibleWeilModels (y : Y ⟶ ptSpec k) (D : ℕ)
    (admissible : Problem k → Prop) : Prop :=
  ∀ e : ℕ, 0 < e → e ≤ D →
    ∃ (W : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of (ParameterRing k e))),
      Nonempty (WeilRepresentation (Spec.algebraMap (ParameterRing k e) (RootRing k e))
        (Spec.algebraMap k (ParameterRing k e)) y w) ∧
      admissible (onParameters w (Spec.algebraMap k (ParameterRing k e)) Set.univ) ∧
      ∃ r d : ℕ, (onParameters w (Spec.algebraMap k (ParameterRing k e)) Set.univ).rankBelow r d

/-- Section 3.1, with specific geometric inputs and the Lang property for
the targets of the specialized fibre-power maps. -/
theorem bounded_degree_of_geometry [CharZero k] (y : Y ⟶ ptSpec k) (D : ℕ)
    {admissible : Problem k → Prop} {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop}
    (models : HasEligibleWeilModels y D admissible)
    (geometry : HasStratifications admissible target) (lang : LangFor target) :
    ∃ C : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C := by
  apply bounded_degree_of_polynomials y D
  intro e he hd
  obtain ⟨W, w, ⟨rep⟩, helig, r, d, hdim⟩ := models e he hd
  have bound := bounded_by_stratifications geometry lang r d _ helig hdim
  apply (modelOfUniversalPolynomial e rep).bound
  exact (onParameters_bounded_iff w (Spec.algebraMap k (ParameterRing k e))).mp bound

end Q473.CountBridge
