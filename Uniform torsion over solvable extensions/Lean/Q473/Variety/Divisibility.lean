import Q473.Variety.DivisionOrbit
import Q473.Variety.ComplexDescent
import Q473.Variety.Orbit
import Q473.Variety.Torus
import Q473.Variety.TorusSurj
import Q473.Variety.ClosedBase

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
open Q473.Main

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Multiplication is surjective on geometric points once the complex group
is uniformised. All conjugates of a chosen lift differ by torsion. -/
theorem divisible_of_uniformisation (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : A.Points => n • x) := by
  intro y
  obtain ⟨z, hz⟩ := torus_nsmul_surjective (2 * A.dim) n hn (e (A.toComplex ι y))
  let x := e.symm z
  have hx : n • x = A.toComplex ι y := by
    apply e.injective
    rw [map_nsmul, show e x = z from e.apply_symm_apply z]
    exact hz
  have hfinite := (division_card_of_torus (2 * A.dim) e.toAddMonoidHom e.injective n hn).1
  obtain ⟨R, j, hj, f, he⟩ := affine_factor
    (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from x).left
  have coords : ∀ r : R, f.hom r ∈ Set.range ι := fun r =>
    mem_range_of_finite_orbit ι (f.hom r)
      (A.division_point_orbit_finite ι n x y hx R j f he r)
  obtain ⟨w, hw⟩ := A.complex_descent_of_coordinates ι x R j f he coords
  refine ⟨w, A.toComplex_injective ι ?_⟩
  change A.toComplex ι (n • w) = A.toComplex ι y
  rw [map_nsmul, hw, hx]

theorem closedBase_divisible_of_uniformisation [IsAlgClosed K]
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : A.sections (CMBasePoint K) => n • x) :=
  A.closedBase_divisible n (A.divisible_of_uniformisation ι e n hn)

end Q473.Variety.AbelianVariety
