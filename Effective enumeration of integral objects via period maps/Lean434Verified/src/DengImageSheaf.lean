import DengGradingTop
import HiggsCoordinates

/-! # The actual Higgs contraction image as an untwisted sheaf

A regular multilinear form only has to exist on this sheaf. It need not extend
across its inclusion into the terminal kernel. The image may fail to be a
bundle; the rank and the evaluation used below only involve its generic stalk.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {K M E : ModSh.{0,0,0} X.𝒪} {H T : X.Line} {r d k : ℕ}
local notation "η" => genericPoint X

/-- Inverse line twists cancel on stalks and on regular sections. -/
def undoTwist (E : ModSh.{0,0,0} X.𝒪) (H : X.Line) :
    ((E.twist H⁻¹).twist H).Equiv E where
  stalk x := LinearEquiv.refl _ _
  good := by
    refine Sheets.map_of_regAt fun _ _ hv => ?_
    have h := ModSh.twist_twist_regAt.mp hv
    rw [mul_inv_cancel] at h
    exact ModSh.twist_one_regAt.mp h

variable (hM : M.VB) (u : H.toMod.Hom (K.tensor M))

/-- The coherent image before taking any saturation or determinant. -/
def sliceSheaf : ModSh.{0,0,0} X.𝒪 := (contractCoeff hM u).range.mod.twist H

/-- Untwisted inclusion into the actual kernel, not an abstract rank comparison. -/
def sliceInclusion : (sliceSheaf hM u).Hom K :=
  (undoTwist K H).toHom.comp ((contractCoeff hM u).range.subtype.twist H)

theorem sliceInclusion_injective (x : X) : Function.Injective (sliceInclusion hM u x) :=
  (contractCoeff hM u).range.subtype_injective x

/-- Every stalk vector in the twisted image comes from contraction. -/
def sliceProjection : (cotDual hM).Hom ((sliceSheaf hM u).twist H⁻¹) where
  stalk x := (contractCoeff hM u x).rangeRestrict
  good := by
    refine Sheets.map_of_regAt fun x s hs => ?_
    apply ModSh.twist_twist_regAt.mpr
    rw [inv_mul_cancel]
    exact ModSh.twist_one_regAt.mpr (((contractCoeff hM u).codRestrict
      (contractCoeff hM u).range (fun _ v => ⟨v, rfl⟩)).regAt hs)

theorem sliceProjection_surjective (x : X) : Function.Surjective (sliceProjection hM u x) := by
  rintro ⟨_,v,rfl⟩
  exact ⟨v,rfl⟩

theorem sliceProjection_apply (x : X) (v : cotDual hM x) :
    sliceInclusion hM u x (sliceProjection hM u x v) = contractCoeff hM u x v := rfl

variable [IsIntegral X]

def sliceRank : ℕ := finrank (X.𝒪 η) (sliceSheaf hM u η)

theorem sliceSheaf_finite : Module.Finite (X.𝒪 η) (sliceSheaf hM u η) := by
  have ht := (dual_vbOfRank (rank_of_vb hM)).vb η
  let := ht.finite
  exact Module.Finite.of_surjective (sliceProjection hM u η) (sliceProjection_surjective hM u η)

theorem sliceRank_pos {a : H.toMod η} (ha : u η a ≠ 0) : 0 < sliceRank hM u := by
  have hn : ModSh.lineCoeff u η ≠ 0 := by
    intro hz
    apply ha
    rw [← ModSh.lineCoeff_apply,hz,smul_zero]
  obtain ⟨f,hf⟩ := contractRight_detects (K := K) hM hn
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := sliceSheaf_finite hM u
  apply Module.finrank_pos_iff.mpr
  refine ⟨sliceProjection hM u η f,0,fun he => hf ?_⟩
  change contractCoeff hM u η f = 0
  rw [← sliceProjection_apply,he,map_zero]

/-- No extension of the form to K, generation of K-dual, or local freeness
of the image is used. Distinct slots are allowed. -/
theorem tensor_of_slice_form (φ : ModSh.Multi (fun _ : Fin d => sliceSheaf hM u) T.toMod)
    (hn : φ η ≠ 0) :
    ∃ g : (H^d / T).toMod.Hom (power M d), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, φ η v ≠ 0 := by
    by_contra! hz
    exact hn (MultilinearMap.ext hz)
  choose w hw using fun j => sliceProjection_surjective hM u η (v j)
  have h : twistInputs φ (sliceProjection hM u) η w ≠ 0 := by
    change φ η (fun j => sliceProjection hM u η (w j)) ≠ 0
    rw [funext hw]
    exact hv
  have he : H⁻¹ ^ d * T = (H^d / T)⁻¹ := by rw [inv_pow,inv_div,div_eq_mul_inv,mul_comm]
  have hh : ∃ ψ : ModSh.Multi (fun _ : Fin d => cotDual hM) ((H^d / T)⁻¹).toMod,
      ψ η w ≠ 0 := by
    rw [← he]
    exact ⟨twistInputs φ (sliceProjection hM u),h⟩
  obtain ⟨ψ,hψ⟩ := hh
  exact tensor_line_of_dual hM η ψ w hψ

/-- An injective comparison into a bundle of precisely the image rank gives
an actual nonzero exterior functional on that image, even when singular. -/
theorem exterior_of_comparison {B : ModSh.{0,0,0} X.𝒪}
    (hB : B.VBOfRank (sliceRank hM u)) (v : (sliceSheaf hM u).Hom B)
    (hv : Function.Injective (v η)) :
    ∃ f : ((sliceSheaf hM u).exterior (sliceRank hM u)).Hom B.detLine.toMod, f ≠ 0 := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := sliceSheaf_finite hM u
  let b := finBasisOfFinrankEq (X.𝒪 η) (sliceSheaf hM u η)
    (show finrank (X.𝒪 η) (sliceSheaf hM u η) = sliceRank hM u from rfl)
  refine ⟨hB.detEquiv.toHom.comp (v.exterior _), fun hz => ?_⟩
  apply LogDifferential.volume_ne_zero hB (x := η)
    (b.linearIndependent.map' (v η) (LinearMap.ker_eq_bot.mpr hv))
  have h := congrArg (fun g => g.stalk η (Wedge.wedge (X.𝒪 η) (sliceRank hM u) b)) hz
  change hB.detLinearEquiv η (v.exterior _ η (Wedge.wedge (X.𝒪 η) _ b)) = 0 at h
  rw [v.exterior_wedge] at h
  exact h

#print axioms sliceInclusion_injective
#print axioms sliceProjection_surjective
#print axioms sliceRank_pos
#print axioms tensor_of_slice_form
#print axioms exterior_of_comparison
end Positive.Active.Deng
end
