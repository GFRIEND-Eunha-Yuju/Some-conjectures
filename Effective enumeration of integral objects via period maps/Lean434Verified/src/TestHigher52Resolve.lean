import TestHigher52Global

/-! One modification of the actual Plücker ideal: a Higgs-killed subbundle
with its divided determinant line, and effective comparison all the way
back to the determinant before the first saturation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry.Volume
open Scheme.IdealSheafData Positive.TheoremSix.FibreModification
namespace Positive.Active.Deng.Higher52
open SatSingular SatSingular.ResolveRank44 TorsionDet Higgs.Plucker KernelSym
set_option autoImplicit false
set_option maxRecDepth 6144
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {E N P : ModSh.{0,0,0} X.𝒪}
  {r : ℕ} (π : X ⟶ Sp ℂ) [Smooth π] (hN : N.VB)
  (hE : E.FT) (hr : genericRank E = r) (j : E.Hom N) (θ : N.Hom P)
local notation "p₁" => pluckerArrow π hE hr hN.fp j
local notation "M₁" => kernelForms π hN.fp r

local notation "S₀" => detLine π hE hr

def ResolvedImage (U : X.Line) : Prop :=
  ∃ (I : X.IdealSheafData) (Z : Scheme.{0}) (t : Z ⟶ X),
    (∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range ((p₁) x))) ∧
    (∀ x : X, Order.coheight x ≤ 1 → I.stalk x = ⊤) ∧
    Tower t ∧ (I.comap t).IsCartier ∧ Birat t ∧
    ∃ (_ : Smooth (t ≫ π)) (_ : IsIntegral Z), Eff (cartierLine (I.comap t)) ∧
    (∀ x ∉ baseLocus (p₁), x ∈ isoLocus t) ∧
    let B := t.lineMap (detLine π hE hr)⁻¹ / cartierLine (I.comap t)
    ∃ q : (t.map𝒪.pullMod M₁).Hom B.toMod, (∀ z, Surjective (q z)) ∧
      (∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w)) ∧
      (∀ z, StrictAt π hN j t B q θ z) ∧
      ∃ h : Subbundle (r := r) j t θ,
        let D' := detLine (t ≫ π) h.1.fp.ft h.2.1
        (t.lineMap (S₀) * cartierLine (I.comap t)).Isomorphic D' ∧
        B.Isomorphic D'⁻¹ ∧ Eff (D' / t.lineMap U)

/-- The first saturation credit and the *whole* exceptional divisor
contribute with the same sign. No moving-cone implication is used. -/
theorem resolve_image {U : X.Line} (hr0 : 0 < r) (hu : Eff ((S₀) / U))
    (ha : Normalized π hN hE hr j θ) : ResolvedImage π hN hE hr j θ U := by
  obtain ⟨I,Z,t,hi,h1,ht,hs,hc,hb,hZ,he,hiso,q,hq,hm,hframe⟩ := ha
  have : IsProper t := ht.proper
  have := hb.isDominant
  let L := cartierLine (I.comap t)
  let B := t.lineMap (S₀)⁻¹ / L
  have hz : ∀ z, StrictAt π hN j t B q θ z := fun z ↦
    strict_basis π hN hE hr j t B q θ hr0 I hc hm z (hframe z)
  have h := bundle_of_frames π hN j t B q θ hz
  let D' := detLine (t ≫ π) h.1.fp.ft h.2.1
  obtain ⟨u,hu',_⟩ := strict_det π hN hE hr j t B q h.1.fp.ft h.2.1 θ I hc hm hz
  have e : (t.lineMap (S₀) * L).Isomorphic D' := ⟨u,hu'⟩
  refine ⟨I,Z,t,hi,h1,ht,hc,hb,hs,hZ,he,hiso,q,hq,hm,hz,h,e,?_,?_⟩
  · have ee : B = (t.lineMap (S₀) * L)⁻¹ := by unfold B; rw [map_inv,div_eq_mul_inv,mul_inv]
    change B.Isomorphic D'⁻¹
    rw [ee]
    exact e.inv
  · have hh : Eff (t.lineMap (S₀) * L / t.lineMap U) := by
      rw [mul_div_right_comm,← map_div]
      exact (hu.pull t).mul he
    rw [div_eq_mul_inv] at hh ⊢
    exact hh.of_isomorphic (e.mul (.refl _))

#print axioms resolve_image
end Positive.Active.Deng.Higher52
end
