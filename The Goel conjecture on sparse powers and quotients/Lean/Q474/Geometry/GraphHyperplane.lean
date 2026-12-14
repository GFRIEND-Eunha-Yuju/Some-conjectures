import Q474.Geometry.LogOperators
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-!
Pull a linear form back from projective space. At each stalk divide
by a coordinate which is a unit there. The generic coordinates are
specified projectively, so their common scaling factor disappears.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {Y : Scheme.{0}} {K β : Type} [Field K] [Fintype β]

noncomputable def graphHyperplane (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace β)
    (c : β → K) : Y.Raw :=
  ∑ i, π.spCoord (c i) * φ.rawMap (PSpace.X i)

theorem graphHyperplane_reg (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace β) (c : β → K) :
    (φ.lineMap (PSpace.O1 β)).Reg (graphHyperplane π φ c) :=
  reg_sum fun i _ => ((PSpace.generates_pull_X φ).reg i).left_mul
    (fun y => Y.regAt_𝒪.mpr (π.regAt_spCoord (c i) y))

variable [IsIntegral Y]

/-- It suffices to specify actual homogeneous coordinates after pulling
back to any dominant integral chart. -/
theorem graph_coordinates_of_dominant {U : Scheme.{0}} [IsIntegral U]
    (i : U ⟶ Y) [IsDominant i] (φ : Y ⟶ PSpace β) (a : β → U.Raw)
    (ha : PSpace.HasCoords (i ≫ φ) a) (m : β → Y.Fn)
    (hm : ∀ j, U.atGen (a j) = i.mapFn (m j)) (j e : β) :
    Y.atGen (φ.rawMap (PSpace.X j)) * m e =
      Y.atGen (φ.rawMap (PSpace.X e)) * m j := by
  have he := congrArg U.atGen ((PSpace.hasCoords_pull_X (i ≫ φ)).cross ha j e)
  simp only [map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply, i.atGen_rawMap, hm] at he
  apply i.mapFn.injective
  rw [map_mul, map_mul]
  exact he

theorem graphHyperplane_atGen (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace β) (c : β → K) :
    Y.atGen (graphHyperplane π φ c) =
      ∑ i, π.spFn (c i) * Y.atGen (φ.rawMap (PSpace.X i)) := by
  simp only [graphHyperplane, map_sum, map_mul, π.spFn_apply]

/-- In any chart whose distinguished coordinate is invertible the
dehomogenized equation is regular, with exactly the same unit locus. -/
theorem graphHyperplane_chart (π : Y ⟶ Sp K) (φ : Y ⟶ PSpace β)
    (c : β → K) (m : β → Y.Fn) (hm : ∀ i, m i ≠ 0)
    (hcoord : ∀ i j, Y.atGen (φ.rawMap (PSpace.X i)) * m j =
      Y.atGen (φ.rawMap (PSpace.X j)) * m i)
    (y : Y) (e : β) (he : IsUnit (φ.rawMap (PSpace.X e) y)) :
    ∃ z : Y.Os y, Y.toFn y z = (∑ i, π.spFn (c i) * m i) / m e ∧
      (IsUnit z ↔ IsUnit (graphHyperplane π φ c y)) := by
  obtain ⟨z, hz⟩ := MulAction.surjective he.unit (graphHyperplane π φ c y)
  change φ.rawMap (PSpace.X e) y * z = graphHyperplane π φ c y at hz
  have hr := (PSpace.generates_pull_X φ).reg e y
  have hg : Y.atGen (φ.rawMap (PSpace.X e)) * Y.toFn y z =
      Y.atGen (graphHyperplane π φ c) := by
    apply mul_left_cancel₀ ((φ.lineMap (PSpace.O1 β)).coeff_ne_zero y)
    rw [← mul_assoc, ← hr.toFn, ← map_mul, hz, (graphHyperplane_reg π φ c y).toFn]
  refine ⟨z, (eq_div_iff (hm e)).mpr ?_, ?_⟩
  · apply mul_left_cancel₀ (hr.atGen_ne_zero he)
    rw [← mul_assoc, hg, graphHyperplane_atGen, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, hcoord i e, mul_left_comm]
  · rw [← hz, IsUnit.mul_iff, and_iff_right he]

variable {κ : Type} [Fintype κ]

/-- The support itself indexes projective coordinates. This gives the
local quotient in the precise finite-sum form used for Laurent polynomials. -/
theorem graphHyperplane_laurent (π : Y ⟶ Sp K) (s : Finset (κ → ℤ))
    (φ : Y ⟶ PSpace ↥s) (c : (κ → ℤ) → K) (f : κ → Y.Fn)
    (hf : ∀ j, f j ≠ 0)
    (hcoord : ∀ i e : ↥s,
      Y.atGen (φ.rawMap (PSpace.X i)) * (∏ j, f j ^ e.val j) =
      Y.atGen (φ.rawMap (PSpace.X e)) * (∏ j, f j ^ i.val j))
    (y : Y) :
    ∃ e ∈ s, ∃ z : Y.Os y,
      Y.toFn y z = (∑ i ∈ s, π.spFn (c i) * (∏ j, f j ^ i j)) / (∏ j, f j ^ e j) ∧
      (IsUnit z ↔ IsUnit (graphHyperplane π φ (fun i => c i.val) y)) := by
  obtain ⟨e, he⟩ := (PSpace.generates_pull_X φ).exists_isUnit y
  obtain ⟨z, hz, hu⟩ := graphHyperplane_chart π φ (fun i => c i.val)
    (fun i => ∏ j, f j ^ i.val j)
    (fun i => Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hf j)) hcoord y e he
  refine ⟨e.val, e.property, z, ?_, hu⟩
  rw [hz]
  exact congrArg (fun a : Y.Fn => a / (∏ j, f j ^ e.val j))
    (Finset.sum_attach s (fun i => π.spFn (c i) * (∏ j, f j ^ i j)))

open logCotangent

/-- A graph hyperplane cannot meet the generic point of a boundary
component at which the logarithmic volume is a unit. -/
theorem graphHyperplane_unit [CharZero K] {n : ℕ} {π : Y ⟶ Sp K} {D : Set Y}
    (h : SNCN π D n) (y : Y) (hy : y ∈ D)
    [(IsLocalRing.maximalIdeal (Y.Os y)).IsPrincipal]
    (a b : Fin n → MonoidAt D y) (hb : ∀ j, Y.toFn y (α D y (b j)) ≠ 0)
    (det : IsUnit (h.logCot.volume y (fun j =>
      logCotangent.dlog π D y (a j) - logCotangent.dlog π D y (b j))))
    (f : Fin n → Y.Fn) (hf : ∀ j, f j ≠ 0)
    (eq : ∀ j, f j = Y.toFn y (α D y (a j)) / Y.toFn y (α D y (b j)))
    (s : Finset (Fin n → ℤ)) (φ : Y ⟶ PSpace ↥s)
    (c : (Fin n → ℤ) → K) (hc : ∀ i ∈ s, c i ≠ 0)
    (hcoord : ∀ i e : ↥s,
      Y.atGen (φ.rawMap (PSpace.X i)) * (∏ j, f j ^ e.val j) =
      Y.atGen (φ.rawMap (PSpace.X e)) * (∏ j, f j ^ i.val j)) :
    IsUnit (graphHyperplane π φ (fun i => c i.val) y) := by
  obtain ⟨e, he, z, hz, hu⟩ := graphHyperplane_laurent π s φ c f hf hcoord y
  exact hu.mp (stalk_graph_sum_unit h y hy a b hb det f hf eq s e he c (hc e he) z hz)

end Q474.Geometry
