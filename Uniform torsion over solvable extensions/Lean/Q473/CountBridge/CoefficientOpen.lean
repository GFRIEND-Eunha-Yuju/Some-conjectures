import Q473.CountBridge.AffineFiber
import Q473.CountBridge.PolynomialFamily
import Mathlib.RingTheory.Localization.Away.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Q473.CountBridge

universe u
noncomputable section

/-- The principal open in coefficient space where the polynomial is separable. -/
abbrev ParameterRing (k : Type u) [Field k] (n : ℕ) :=
  Localization.Away (separabilityParameter k n)

def openMonic (k : Type u) [Field k] (n : ℕ) : Polynomial (ParameterRing k n) :=
  (universalMonic k n).map (algebraMap (MvPolynomial (Fin n) k) (ParameterRing k n))

abbrev RootRing (k : Type u) [Field k] (n : ℕ) := AdjoinRoot (openMonic k n)

theorem openMonic_monic (k : Type u) [Field k] (n : ℕ) :
    (openMonic k n).Monic :=
  (universalMonic_monic k n).map _

theorem openMonic_separable (k : Type u) [Field k] (n : ℕ) :
    (openMonic k n).Separable := by
  rcases subsingleton_or_nontrivial (ParameterRing k n) with h | h
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  have hu : IsUnit (algebraMap (MvPolynomial (Fin n) k) (ParameterRing k n)
      (resultant (universalMonic k n) (universalMonic k n).derivative)) :=
    IsLocalization.Away.algebraMap_isUnit (separabilityParameter k n)
  rw [map_resultant_monic _ (universalMonic_monic k n),
    ← derivative_map, isUnit_resultant_iff_isCoprime ((universalMonic_monic k n).map _)] at hu
  exact hu

theorem rootRing_finite (k : Type u) [Field k] (n : ℕ) :
    Module.Finite (ParameterRing k n) (RootRing k n) :=
  (openMonic_monic k n).finite_adjoinRoot

theorem rootRing_free (k : Type u) [Field k] (n : ℕ) :
    Module.Free (ParameterRing k n) (RootRing k n) :=
  (openMonic_monic k n).free_adjoinRoot

variable {k : Type u} [Field k] {n : ℕ}

/-- Evaluate the localized coefficient ring at the point defined by a separable polynomial. -/
def coefficientPoint (f : Polynomial k) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = n) : ParameterRing k n →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (separabilityParameter k n)
    (f := MvPolynomial.aeval (fun i : Fin n => f.coeff i.val))
    (isUnit_iff_ne_zero.mpr ((separable_coeff_iff hm hd).mp hs))

theorem coefficientPoint_map (f : Polynomial k) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = n) :
    (openMonic k n).map (coefficientPoint f hm hs hd).toRingHom = f := by
  rw [openMonic, Polynomial.map_map, coefficientPoint, IsLocalization.Away.liftAlgHom_toRingHom,
    IsLocalization.Away.lift_comp]
  exact specialize_universalMonic hm hd

/-- The fibre over the coefficient point is the spectrum of the given root algebra. -/
theorem specialize_openMonic (f : Polynomial k) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = n) :
    ∃ b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (ParameterRing k n)),
      b ≫ Spec.algebraMap k (ParameterRing k n) = 𝟙 _ ∧
      ∃ ι : Spec (CommRingCat.of (AdjoinRoot f)) ≅
          pullback b (Spec.algebraMap (ParameterRing k n) (RootRing k n)),
        ι.hom ≫ pullback.fst _ _ = Spec.algebraMap k (AdjoinRoot f) := by
  let : Algebra (ParameterRing k n) k := (coefficientPoint f hm hs hd).toRingHom.toAlgebra
  let e : k ⊗[ParameterRing k n] RootRing k n ≃ₐ[k] AdjoinRoot f :=
    rootBaseChange _ _ (openMonic k n) f (coefficientPoint_map f hm hs hd)
  refine ⟨Spec.algebraMap (ParameterRing k n) k, ?_, affineFiberIso e, affineFiberIso_fst e⟩
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k => Spec.map g)
  ext x
  exact (coefficientPoint f hm hs hd).commutes x

end
end Q473.CountBridge
