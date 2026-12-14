import Q473.CountBridge.SchemeDimension
import Q473.CountBridge.Power
import Q473.CountBridge.OpenDimension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u
variable {X B : Scheme.{u}} (x : X ⟶ B)

instance forget_geometricallyIrreducible [GeometricallyIrreducible x] (n : ℕ) :
    GeometricallyIrreducible (forget x n) := by
  change GeometricallyIrreducible (pullback.fst (base x n) x)
  infer_instance

instance forget_smoothOfRelativeDimension (r : ℕ) [SmoothOfRelativeDimension r x] (n : ℕ) :
    SmoothOfRelativeDimension r (forget x n) := by
  change SmoothOfRelativeDimension r (pullback.fst (base x n) x)
  infer_instance

theorem irreducible_forgetFiber [GeometricallyIrreducible x] (n : ℕ) (t : power x n) :
    IrreducibleSpace {z : power x (n+1) // forget x n z = t} :=
  irreducible_topologicalFiber (forget x n) t

theorem smooth_fiberOverField (r : ℕ) [SmoothOfRelativeDimension r x] (t : B) :
    SmoothOfRelativeDimension r (x.fiberToSpecResidueField t) := by
  change SmoothOfRelativeDimension r (pullback.snd x (B.fromSpecResidueField t))
  infer_instance

/-- Incomparability for a quasi-finite map gives an upper bound without any
surjectivity assumption on its map of spectra. -/
theorem dim_le_of_quasiFinite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro P Q h
  refine lt_of_le_of_ne (Ideal.comap_mono h.le) ?_
  intro he
  apply h.ne
  apply PrimeSpectrum.ext
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) P.asIdeal Q.asIdeal h.le
    (congrArg PrimeSpectrum.asIdeal he)

theorem dim_le_of_standardSmooth {R S : Type*} [CommRing R] [CommRing S]
    {r : ℕ} {f : R →+* S} (h : f.IsStandardSmoothOfRelativeDimension r)
    (hR : IsField R) : ringKrullDim S ≤ r := by
  letI := hR.toField
  obtain ⟨g, _, hg⟩ := h.exists_etale_mvPolynomial
  letI := g.toAlgebra
  letI : Algebra.Etale (MvPolynomial (Fin r) R) S := hg.toAlgebra
  refine (dim_le_of_quasiFinite (R := MvPolynomial (Fin r) R) (S := S)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- A relative smooth chart over a one-point integral scheme is étale over
affine r-space. The argument permits non-quasi-compact smooth schemes. -/
theorem dim_le_smooth_over_field (r : ℕ) [SmoothOfRelativeDimension r x]
    [IsIntegral B] [Subsingleton B] : topologicalKrullDim X ≤ r := by
  apply dim_le_of_open_charts
  intro z
  obtain ⟨U, _, V, hV, hz, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := r) (f := x) z
  have hU : U = ⊤ := by
    apply top_unique
    intro b _
    rw [Subsingleton.elim b (x z)]
    exact e hz
  subst U
  refine ⟨↥V, inferInstance, Subtype.val, V.2.isOpenEmbedding_subtypeVal, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
  have hd := dim_le_of_standardSmooth hs (isField_of_isIntegral_of_subsingleton B)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hd
  change topologicalKrullDim (Spec Γ(X, V)) ≤ r at hd
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at hd
  exact hd

theorem dim_le_smoothFiber (r : ℕ) [SmoothOfRelativeDimension r x] (t : B) :
    topologicalKrullDim {z : X // x z = t} ≤ r := by
  rw [← dim_schemeFiber_eq x t]
  letI := smooth_fiberOverField x r t
  letI : Subsingleton (Spec (B.residueField t)) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (B.residueField t)).injective
      (Subsingleton.elim (α := PrimeSpectrum (B.residueField t)) _ _)⟩
  exact dim_le_smooth_over_field (x.fiberToSpecResidueField t) r

theorem dim_le_forgetFiber (r : ℕ) [SmoothOfRelativeDimension r x]
    (n : ℕ) (t : power x n) :
    topologicalKrullDim {z : power x (n + 1) // forget x n z = t} ≤ r :=
  dim_le_smoothFiber (forget x n) r t

theorem dim_lt_forgetSlice (r : ℕ) [SmoothOfRelativeDimension r x]
    [GeometricallyIrreducible x] (n : ℕ) (t : power x n)
    {Z : Set (power x (n+1))} (hZ : IsClosed Z)
    (ht : t ∉ Q473.Height.wholeFiberLocus (forget x n) Z) :
    topologicalKrullDim {y : {z : power x (n+1) // forget x n z = t} // y.val ∈ Z} < r := by
  letI := irreducible_forgetFiber x n t
  rcases (dim_le_forgetFiber x r n t).lt_or_eq with h | h
  · exact (topologicalKrullDim_subspace_le _ {y : {z : power x (n+1) // forget x n z = t} |
      y.val ∈ Z}).trans_lt h
  · exact (dim_lt_fiber hZ ht h).trans_eq h

end Q473.CountBridge
