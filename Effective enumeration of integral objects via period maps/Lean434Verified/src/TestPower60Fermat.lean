import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import Mathlib.Algebra.MvPolynomial.Expand

/-! The coordinate power map of projective space over ℤ, with the actual maps
on the rings of sections of the standard affine opens. -/
noncomputable section
namespace Q478.Power60.Fermat
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open AlgebraicGeometry.PSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (ι : Type) (n : ℕ)

theorem generates : (O1 ι ^ n).Generates (fun i : ι ↦ X i ^ n) :=
  (generates_X ι).pow n

/-- On homogeneous coordinates the map is `[xᵢ] ↦ [xᵢⁿ]`. -/
def power : PSpace ι ⟶ PSpace ι := (generates ι n).hom

theorem coords : HasCoords (power ι n) (fun i ↦ X i ^ n) :=
  (generates ι n).hasCoords

theorem line : ((power ι n).lineMap (O1 ι)).Isomorphic (O1 ι ^ n) :=
  (generates ι n).hom_lineMap

variable {ι n} (hn : 0 < n)
include hn

theorem preimage (i : ι) : power ι n ⁻¹ᵁ chart i = chart i := by
  rw [(coords ι n).preimage_chart, Scheme.unitOpen_pow _ _ hn.ne', unitOpen_X]

theorem app_ratio (i j : ι) :
    (power ι n).appLE (chart i) (chart i) (preimage hn i).ge (ratio i j) = ratio i j ^ n := by
  apply (PSpace ι).germOs_ext
  intro x hx
  apply (((isUnit_X i x).mpr hx).pow n).mul_right_inj.mp
  have h := (coords ι n).mul_appLE_ratio i j (preimage hn i).ge x hx
  simp only [Pi.pow_apply] at h
  rw [h, map_pow, ← mul_pow, X_mul_ratio]

/-- Conjugacy on coordinate rings, including all coefficients and polynomials. -/
theorem app_expand (i : ι) (f : MvPolynomial {j : ι // j ≠ i} ℤ) :
    (power ι n).appLE (chart i) (chart i) (preimage hn i).ge (chartEquiv i f) =
      chartEquiv i (MvPolynomial.expand n f) := by
  let a := (power ι n).appLE (chart i) (chart i) (preimage hn i).ge
  have e : a.hom.comp (chartEquiv i).toRingHom =
      (chartEquiv i).toRingHom.comp (MvPolynomial.expand n).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    intro j
    change a (chartEquiv i (MvPolynomial.X j)) =
      chartEquiv i (MvPolynomial.expand n (MvPolynomial.X j))
    rw [MvPolynomial.expand_X, map_pow, chartEquiv_X]
    exact app_ratio hn i j
  exact DFunLike.congr_fun e f

#print axioms power
#print axioms generates
#print axioms coords
#print axioms line
#print axioms preimage
#print axioms app_ratio
#print axioms app_expand
end Q478.Power60.Fermat
