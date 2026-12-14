import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence
namespace Q474.Geometry
noncomputable section

private theorem affine_stalk_ratio {P : Scheme.{0}} {U : P.Opens} (hU : IsAffineOpen U)
    (y : P) (hy : y ∈ U) (z : P.Os y) :
    ∃ a b : Γ(P, U), IsUnit (P.germOs U y hy b) ∧
      z * P.germOs U y hy b = P.germOs U y hy a := by
  let w : U := ⟨y,hy⟩
  let := P.presheaf.algebra_section_stalk w
  let := hU.isLocalization_stalk w
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (hU.primeIdealOf w).asIdeal.primeCompl
    (show P.presheaf.stalk w from z)
  exact ⟨a,b.val,IsLocalization.map_units (P.presheaf.stalk w) b,hab⟩

variable {K ι : Type} [Field K]
local notation "P" => Sp K ⨯ PSpace ι

private theorem homogeneous_stalk_ratio (y : ↥(P)) (z : (P).Os y) :
    ∃ (d : ℕ) (p q : MvPolynomial ι K), 0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      IsUnit (PSpace.poly q y) ∧ PSpace.poly p y = z * PSpace.poly q y := by
  obtain ⟨i,hy⟩ := PSpace.exists_mem_relChart _ y
  obtain ⟨a,b,hb,hab⟩ := affine_stalk_ratio (PSpace.isAffineOpen_relChart (Sp K) i) y hy z
  obtain ⟨d,hd,⟨p,hp,ha⟩,q,hq,hb'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((PSpace.eventually_exists_chartPoly i a).and
      (PSpace.eventually_exists_chartPoly i b))).exists
  refine ⟨d,p,q,hd,hp,hq,?_⟩
  rw [PSpace.poly_eq i hp y hy,PSpace.poly_eq i hq y hy,ha,hb']
  exact ⟨(((PSpace.isUnit_relX _ _ _).mpr hy).pow d).mul hb,
    by rw [← hab,mul_left_comm]⟩

theorem generic_ratio {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ P) [IsClosedImmersion f]
    (r : X.Fn) :
    ∃ (d : ℕ) (p q : MvPolynomial ι K), 0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      X.atGen (f.rawMap (PSpace.poly q)) ≠ 0 ∧
      X.atGen (f.rawMap (PSpace.poly p)) = r * X.atGen (f.rawMap (PSpace.poly q)) := by
  let x := genericPoint X
  let r' : X.Os x := r
  have hs : Function.Surjective (f.mapOs x) := f.stalkMap_surjective x
  obtain ⟨z,hz⟩ := hs r'
  obtain ⟨d,p,q,hd,hp,hq,hu,he⟩ := homogeneous_stalk_ratio (f x) z
  refine ⟨d,p,q,hd,hp,hq,?_⟩
  change f.mapOs x (PSpace.poly q (f x)) ≠ 0 ∧
    f.mapOs x (PSpace.poly p (f x)) = r' * f.mapOs x (PSpace.poly q (f x))
  refine ⟨(hu.map (f.mapOs x)).ne_zero,?_⟩
  rw [he,map_mul,hz]

theorem generic_ratio_fin {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ P) [IsClosedImmersion f]
    {n : ℕ} (e : ι ≃ Fin n) (r : X.Fn) :
    ∃ (d : ℕ) (p q : MvPolynomial (Fin n) K), 0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      X.atGen (f.rawMap (PSpace.poly (MvPolynomial.rename e.symm q))) ≠ 0 ∧
      X.atGen (f.rawMap (PSpace.poly (MvPolynomial.rename e.symm p))) =
        r * X.atGen (f.rawMap (PSpace.poly (MvPolynomial.rename e.symm q))) := by
  obtain ⟨d,p,q,hd,hp,hq,hu,he⟩ := generic_ratio f r
  refine ⟨d,MvPolynomial.rename e p,MvPolynomial.rename e q,hd,
    hp.rename_isHomogeneous,hq.rename_isHomogeneous,?_⟩
  simpa [MvPolynomial.rename_rename] using And.intro hu he

end
end Q474.Geometry
