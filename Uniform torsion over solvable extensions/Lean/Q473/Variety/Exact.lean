import Q473.Variety.ComplexDescent
import Q473.Variety.CoordinateOrbit
import Q473.Variety.Orbit
import Q473.Variety.Torus
import Q473.Variety.Roots

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
open Q473.Main

variable {K : Type} [Field K] (A : AbelianVariety K)

theorem geometric_of_finite_complex_division (ι : AlgebraicClosure K →+* ℂ) (n : ℕ)
    [Finite ↥(division (A.ComplexPoints ι) n)]
    (x : A.ComplexPoints ι) (hx : n • x = 0) : ∃ y : A.Points, A.toComplex ι y = x := by
  obtain ⟨R, j, hj, f, he⟩ := affine_factor
    (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from x).left
  refine A.complex_descent_of_coordinates ι x R j f he ?_
  intro r
  exact mem_range_of_finite_orbit ι (f.hom r)
    (A.coordinate_orbit_finite ι n x hx R j f he r)

/-- In the presence of a complex uniformisation the actual base extension
identifies the full geometric n-torsion with the n-torsion of the torus. -/
def torusComparison (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    ↥(division A.Points n) ≃+ ↥(division (Fin (2 * A.dim) → Additive Circle) n) := by
  let F := e.toAddMonoidHom.comp (A.toComplex ι)
  have inj : Function.Injective F := e.injective.comp (A.toComplex_injective ι)
  let f : ↥(division A.Points n) →+ ↥(division (Fin (2 * A.dim) → Additive Circle) n) :=
    AddMonoidHom.mk' (fun x => ⟨F x.val, by
      change n • F x.val = 0
      rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]⟩)
      (fun x y => Subtype.ext (F.map_add x.val y.val))
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · exact fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
  · intro z
    have hfinite := (division_card_of_torus (2 * A.dim) e.toAddMonoidHom e.injective n hn).1
    have hz : n • e.symm z.val = 0 := by
      rw [← map_nsmul, show n • z.val = 0 from z.property, map_zero]
    obtain ⟨y, hy⟩ := A.geometric_of_finite_complex_division ι n (e.symm z.val) hz
    have hy0 : n • y = 0 := by
      apply A.toComplex_injective ι
      rw [map_nsmul, hy, hz, map_zero]
    refine ⟨⟨y, hy0⟩, Subtype.ext ?_⟩
    change e (A.toComplex ι y) = z.val
    rw [hy, e.apply_symm_apply]

def divisionEquiv (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    ↥(division A.Points n) ≃+ (Fin (2 * A.dim) → ZMod n) :=
  (A.torusComparison ι e n hn).trans (torusDivisionEquiv _ n hn)

theorem division_card_eq (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    Finite ↥(division A.Points n) ∧ Nat.card ↥(division A.Points n) = n ^ (2 * A.dim) := by
  have B := A.divisionEquiv ι e n hn
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨Finite.of_injective B B.injective, ?_⟩
  rw [Nat.card_congr B.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

end Q473.Variety.AbelianVariety
