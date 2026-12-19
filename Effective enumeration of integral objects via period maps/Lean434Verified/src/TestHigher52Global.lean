import TestHigher52Det

/-! Glue the local unit comparisons by dividing regular sections, not
by assuming a compatibility of independently selected pivots. -/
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
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
variable {X Z : Scheme.{0}} [IsIntegral X] {E N P : ModSh.{0,0,0} X.𝒪}
  {r : ℕ} (π : X ⟶ Sp ℂ) [Smooth π] (hN : N.VB)
  (hE : E.FT) (hr : genericRank E = r) (j : E.Hom N)
  (t : Z ⟶ X) (B : Z.Line) (q : (t.map𝒪.pullMod (kernelForms π hN.fp r)).Hom B.toMod)
  [IsIntegral Z] [IsDominant t] [QuasiCompact t]
local notation "p₁" => pluckerArrow π hE hr hN.fp j
local notation "M₁" => kernelForms π hN.fp r
local notation "J₁" => t.map𝒪.pullHom j
local notation "S₁" => saturation (J₁)

open scoped nonZeroDivisors

/-- Nonzero at the stalk (not necessarily on its fibre) suffices. -/
theorem near_nzd {L : X.Line} {x : X} {s : X.Raw} (hs : L.RegAt x s) (h : s x ≠ 0) :
    ∀ᶠ y in 𝓝 x, s y ∈ (X.Os y)⁰ := by
  have hn : X.atGen s ≠ 0 := by
    intro he
    exact h (X.toFn_injective x (by rw [hs.toFn,he,mul_zero,map_zero]))
  filter_upwards [hs.eventually] with y hy
  apply mem_nonZeroDivisors_of_ne_zero
  intro he
  exact (mul_ne_zero (L.coeff_ne_zero y) hn) (hy.toFn.symm.trans (by rw [he,map_zero]))

variable [Smooth (t ≫ π)]
local notation "d₁" => detMap π hE hr
local notation "α₁" => toSaturation (J₁)

/-- The exact Cartier divisor, with its multiplicities, compares the two
honest determinant lines. The unit giving the isomorphism also intertwines
the determinant maps on all pulled-back original tuples. -/
theorem strict_det (hF : (S₁).mod.FT) (hr' : genericRank (S₁).mod = r)
    (θ : N.Hom P) (I : X.IdealSheafData) (hc : (I.comap t).IsCartier)
    (he : ∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w))
    (hz : ∀ z, StrictAt π hN j t B q θ z) :
    ∃ u : Z.Rawˣ, LineBundle.principal Z.𝒪 u *
        (t.lineMap (detLine π hE hr) * cartierLine (I.comap t)) = detLine (t ≫ π) hF hr' ∧
      ∀ (z : Z) (v : Fin r → E (t z)),
        (t.mapOs z ((d₁) (t z) (E.wedgeSh r (t z) v)) * cartierSection (I.comap t) z) * u.val z =
          detMap (t ≫ π) hF hr' z ((S₁).mod.wedgeSh r z (fun k ↦ (α₁) z (t.map𝒪.unitMod E z (v k)))) := by
  choose a ha ea using fun z ↦ compare_at π hN hE hr j t B q hF hr' θ I he z (hz z)
  have hu : IsUnit (show Z.Raw from a) := Pi.isUnit_iff.mpr ha
  refine ⟨hu.unit,LineBundle.principal_mul_eq_iff.mpr ?_,ea⟩
  intro z
  obtain ⟨v,hv⟩ := nonzero_tuple π hE hr (t z)
  choose w hw ew using fun k ↦ E.exists_regAt (v k)
  let s : X.Raw := fun x ↦ (d₁) x (E.wedgeSh r x (fun k ↦ w k x))
  let F := cartierSection (I.comap t)
  let L := t.lineMap (detLine π hE hr) * cartierLine (I.comap t)
  have hs : (detLine π hE hr).RegAt (t z) s :=
    LineBundle.toMod_regAt.mp ((d₁).regAt (E.regAt_wedge (v := w) hw))
  have hL : L.RegAt z (t.rawMap s * F) := (hs.pull t z).mul ((cuts_cartier hc).reg z)
  have hn : (t.rawMap s * F) z ≠ 0 := by
    apply mul_ne_zero _ (nonZeroDivisors.ne_zero ((cuts_cartier hc).regular hc z))
    change t.mapOs z (s (t z)) ≠ 0
    rw [map_ne_zero_iff _ (map_inj t z)]
    simp only [s,ew]
    exact hv
  apply hL.div (near_nzd hL hn)
  let w' : Fin r → (S₁).mod.Raw := fun k ↦ (α₁).rawMap ((t.map𝒪.unitMod E).rawMap (w k))
  have hw' : ∀ k, (S₁).mod.RegAt z (w' k) :=
    fun k ↦ (α₁).regAt ((t.map𝒪.unitMod E).regAt (hw k))
  let d := detMap (t ≫ π) hF hr'
  have eq : t.rawMap s * F * hu.unit.val =
      (show Z.Raw from fun y ↦ d y ((S₁).mod.wedgeSh r y (fun k ↦ w' k y))) :=
    funext fun y ↦ ea y (fun k ↦ w k (t y))
  change (L * (detLine (t ≫ π) hF hr' / L)).RegAt z (t.rawMap s * F * hu.unit.val)
  rw [mul_div_cancel,eq]
  exact LineBundle.toMod_regAt.mp (d.regAt ((S₁).mod.regAt_wedge (v := w') hw'))

#print axioms strict_det
end Positive.Active.Deng.Higher52
end
