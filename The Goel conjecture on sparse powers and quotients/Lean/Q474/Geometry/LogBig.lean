import Q474.Geometry.PluckerSections
import Q474.Geometry.BigGauss

/-! Logarithmic general type from a torus presentation of the function field. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
  {κ : Type} [Fintype κ] {n : ℕ} {D : Set X}

set_option maxHeartbeats 2200000 in
/-- No additional divisor over a singular point of the interior is
required. The given functions only have to be units off the boundary. -/
theorem log_big_of_noEulerDirection
    (π : X ⟶ Sp K) [IsProper π] [CharZero X.Fn] (h : SNCN π D n)
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn Dᶜ (f i))
    (hunit : ∀ i y, y ∉ D → IsUnit (f i y)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range (fun i => X.atGen (f i))) = ⊤ →
    NoEulerDirection (genericEquations K (fun i => X.atGen (f i))) →
    Big (logCanonical π D) := by
  let _ := π.spFn.toAlgebra
  intro hgen hfin
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let x : κ → X.Fn := fun i => X.atGen (f i)
  have hd := h.snc.nc.isCartier
  have hg : genericPoint X ∉ D :=
    (isUnit_boundarySection h.snc.nc.isClosed hd).mp
      ((isUnit_iff_ne_zero (a := X.atGen (boundarySection D))).mpr
        (nonZeroDivisors.ne_zero ((cuts_boundary hd).regular hd (genericPoint X))))
  have hx : ∀ i, x i ≠ 0 := fun i =>
    (show IsUnit (x i) from hunit i (genericPoint X) hg).ne_zero
  obtain ⟨b, c, hc, family⟩ := pluckerSections h f hf hunit
  choose s hs he using family
  obtain ⟨j, hj⟩ := exists_dlog_det b x hx hgen
  apply big_logCanonical_of_detLine h
  refine big_of_logarithmic_minors π _ s hs x hx j c hc
    (differentialBasis b) hgen hfin ?_ (differentialBasis b).span_eq ?_
  · rwa [logPivot_det]
  · intro q
    rw [logPivot_det]
    exact he q

theorem log_big_of_finite_torus_stabilizer
    (π : X ⟶ Sp K) [IsProper π] [CharZero X.Fn] (h : SNCN π D n)
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn Dᶜ (f i))
    (hunit : ∀ i y, y ∉ D → IsUnit (f i y)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range (fun i => X.atGen (f i))) = ⊤ →
    (torusStabilizer (genericEquations K (fun i => X.atGen (f i)))).Finite →
    Big (logCanonical π D) := by
  let _ := π.spFn.toAlgebra
  intro hgen hfin
  exact log_big_of_noEulerDirection π h f hf hunit hgen
    (noEulerDirection_of_finite _ hfin)

end Q474.Geometry
