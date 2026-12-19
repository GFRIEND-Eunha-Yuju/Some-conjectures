import TestHigher52Strict
import TestHigher52Apply

/-! The strict image is a subbundle everywhere, not just off the old bad set.
Use the ambient splitting to obtain the adapted algebraic frames used by
`GramImage.OpenRank`, including all exceptional stalks. -/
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


open SatSingular.GramImage.OpenRank
open private spread_adapted from DengRankBad
open private split_bases from DengKernelStrata

def StrictAt (θ : N.Hom P) (z : Z) : Prop :=
    ∃ (ℓ : Fin r → Dual (X.𝒪 (t z)) (N (t z)))
      (b : Basis (Fin r) (Z.𝒪 z) ((S₁).mod z)),
      let w := (S₁).subtype z ∘ b
      IsUnit (coords π hN t B q z (minor ℓ)) ∧
      (∀ k l, evBC (t.map𝒪.isBC_unitMod N z) (ℓ l) (w k) = if k = l then 1 else 0) ∧
      (∀ k, t.map𝒪.pullHom θ z (w k) = 0) ∧
      ∀ g : Fin r → Dual (X.𝒪 (t z)) (N (t z)),
        coords π hN t B q z (minor g) = coords π hN t B q z (minor ℓ) *
          (Matrix.of fun k l ↦ evBC (t.map𝒪.isBC_unitMod N z) (g l) (w k)).det

/-- `Adapted` includes a frame of the complement in the ambient bundle. -/
def Subbundle (θ : N.Hom P) : Prop :=
  (S₁).mod.VBOfRank r ∧ genericRank (S₁).mod = r ∧ (S₁) ≤ (t.map𝒪.pullHom θ).ker ∧
    ∀ z : Z, ∃ v : Fin r → (S₁).mod.Raw, ∀ᶠ y in 𝓝 z, Adapted (S₁).subtype v y

omit [IsDominant t] [QuasiCompact t] in
theorem bundle_of_frames [Smooth (t ≫ π)] (θ : N.Hom P)
    (hz : ∀ z, StrictAt π hN j t B q θ z) : Subbundle (r := r) j t θ := by
  have hb := (t.map𝒪.isBC_unitMod N).vb hN
  have hf := saturation_fp (t ≫ π) hb.fp (J₁)
  have hgr : genericRank (S₁).mod = r := by
    let : Field (Z.𝒪 (genericPoint Z)) := inferInstanceAs (Field Z.Fn)
    obtain ⟨_,b,_⟩ := hz (genericPoint Z)
    exact (finrank_eq_card_basis b).trans (Fintype.card_fin r)
  refine ⟨?_,hgr,?_,?_⟩
  · intro z
    obtain ⟨_,b,_⟩ := hz z
    choose v hv ev using fun i ↦ (S₁).mod.exists_regAt (b i)
    exact ModSh.freeAt_iff_basis.mpr ⟨v,hv,(hf z).eventually_basis hv b (fun i ↦ (ev i).symm)⟩
  · refine ModSh.Sub.le_def.mpr fun z v hv ↦ ?_
    obtain ⟨_,b,_,_,hθ,_⟩ := hz z
    have h : (t.map𝒪.pullHom θ z).comp ((S₁).subtype z) = 0 := b.ext hθ
    exact DFunLike.congr_fun h (show (S₁).mod z from ⟨v,hv⟩)
  · intro z
    obtain ⟨ℓ,b,_,hw,_⟩ := hz z
    let e := evBC (t.map𝒪.isBC_unitMod N z) ∘ ℓ
    let p : (t.map𝒪.pullMod N z) →ₗ[Z.𝒪 z] (S₁).mod z := ∑ k, (e k).smulRight (b k)
    have hp : p.comp ((S₁).subtype z) = LinearMap.id := by
      apply b.ext
      intro k
      change p (((S₁).subtype z ∘ b) k) = b k
      simp only [p,LinearMap.sum_apply,LinearMap.smulRight_apply]
      change ∑ l, evBC (t.map𝒪.isBC_unitMod N z) (ℓ l) (((S₁).subtype z ∘ b) k) • b l = b k
      simp only [hw]
      simp
    let := (hb z).free
    let := (hb z).finite
    let : IsLocalRing (Z.𝒪 z) := inferInstanceAs (IsLocalRing (Z.Os z))
    obtain ⟨_,_,a,c,hc⟩ := split_bases ((S₁).stalk z) p hp
    rw [← hgr]
    exact spread_adapted (S₁).subtype z (hf z) (hb.fp z) a c hc

#print axioms bundle_of_frames
end Positive.Active.Deng.Higher52
end
