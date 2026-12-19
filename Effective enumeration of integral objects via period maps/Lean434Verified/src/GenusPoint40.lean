import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

/-! The effective Cartier divisor of a single closed point on a smooth integral curve. -/
noncomputable section
open AlgebraicGeometry Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

namespace GenusPoint40

variable (Y : SchFT ℂ)

private theorem point_colength (p : Y.X) (hp : IsClosed {p}) :
    (boundaryIdeal {p}).colength p = 1 := by
  rw [boundaryIdeal_of_isClosed hp]
  apply colength_vanishingIdeal
  exact ⟨rfl, fun y hy _ ↦ (show y = p from hy).le⟩

/-- The reduced singleton cuts out the residue field at its unique point. -/
theorem point_stalk (p : Y.X) (hp : IsClosed {p}) :
    (boundaryIdeal {p}).stalk p = IsLocalRing.maximalIdeal (Y.X.Os p) := by
  have h := point_colength Y p hp
  rw [colength, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
    ← Ideal.isMaximal_def] at h
  exact IsLocalRing.eq_maximalIdeal h

variable [Smooth Y.π] [IsIntegral Y.X] (hd : topologicalKrullDim Y.X = 1)
    (p : Y.X) (hp : IsClosed {p})
include hd hp

/-- The stalk is a DVR: closedness makes the height term in the dimension formula zero. -/
theorem point_dvr : IsDiscreteValuationRing (Y.X.Os p) := by
  have hmin : IsMin p := by
    intro y hy
    have e : y = p := (Scheme.le_iff_specializes.mp hy).mem_closed hp rfl
    exact e.ge
  have hc := Y.π.height_add_coheight_of_irreducible p
  rw [Order.height_eq_zero.mpr hmin, zero_add, hd] at hc
  have h : Order.coheight p = 1 := WithBot.coe_eq_coe.mp hc
  have := Y.π.isRegularLocalRing p
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  rw [Scheme.coheight_of_regular] at h
  exact_mod_cast h

/-- A uniformizer generates the ideal at `p`; away from `p` it is the unit ideal. -/
theorem point_cartier : (boundaryIdeal {p}).IsCartier := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  refine ⟨fg _, fun x ↦ ?_⟩
  by_cases hx : x = p
  · subst x
    have := point_dvr Y hd p hp
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (Y.X.Os p)
    exact ⟨u, mem_nonZeroDivisors_of_ne_zero hu.ne_zero,
      (point_stalk Y p hp).trans ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hu)⟩
  · refine ⟨1, one_mem _, ?_⟩
    rw [Ideal.span_singleton_one]
    exact not_not.mp fun hn ↦ hx ((mem_support_boundaryIdeal hp).mp
      ((mem_support_iff_stalk_ne_top _).mpr hn))

/-- `boundaryLine {p}` is `𝒪(p)` and `boundarySection {p}` is its standard section. -/
theorem point_cuts : Cuts (boundaryIdeal {p}) (boundaryLine {p}) (boundarySection {p}) :=
  cuts_boundary (point_cartier Y hd p hp)

/-- The degree comes from the single stalk of colength one, not a point count with
an imposed multiplicity. -/
theorem point_degree [IsProjective Y.π] : degree (boundaryLine {p}) = 1 := by
  have hc := point_cuts Y hd p hp
  have hn : boundarySection {p} ≠ 0 := fun e ↦
    (nonZeroDivisors.ne_zero (hc.regular (point_cartier Y hd p hp) p)) (congrFun e p)
  rw [degree_eq_zeros Y.π hd hc.reg hn]
  change ((∑ᶠ x, (vanishing (boundarySection {p}) x).toNat : ℕ) : ℤ) = 1
  have h : vanishing (boundarySection {p}) p = 1 := by
    have hl := point_colength Y p hp
    rwa [colength, hc.stalk] at hl
  rw [finsum_eq_single _ p, h]
  · rfl
  · intro x hx
    rw [(vanishing_eq_zero x).mpr ((isUnit_boundarySection hp (point_cartier Y hd p hp)).mpr hx)]
    rfl

/-- A regular section of degree one, invertible off `p` and generating its maximal ideal. -/
theorem exists_point_line [IsProjective Y.π] :
    ∃ (L : Y.X.Line) (s : Y.X.Raw), L.Reg s ∧ degree L = 1 ∧
      (∀ x, x ≠ p → IsUnit (s x)) ∧ Ideal.span {s p} = IsLocalRing.maximalIdeal (Y.X.Os p) := by
  have hc := point_cuts Y hd p hp
  exact ⟨boundaryLine {p}, boundarySection {p}, hc.reg, point_degree Y hd p hp,
    fun _ hx ↦ (isUnit_boundarySection hp (point_cartier Y hd p hp)).mpr hx,
    (hc.stalk p).symm.trans (point_stalk Y p hp)⟩

end GenusPoint40
