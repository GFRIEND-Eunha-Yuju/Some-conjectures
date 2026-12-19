import TestHigher52Span

/-! Identification with the genuine strict transform in the pulled-back
Hodge bundle. The saturation is not taken in a larger Higgs kernel. -/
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

/-- The normalized columns form a basis of the strict transform, split in
its ambient bundle, with the SAME pivot for the full list of minors. -/
theorem strict_basis (θ : N.Hom P) (hr0 : 0 < r) (I : X.IdealSheafData)
    (hc : (I.comap t).IsCartier)
    (he : ∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w))
    (z : Z) (hz : SplitAt π hN t B q θ z) :
    ∃ (ℓ : Fin r → Dual (X.𝒪 (t z)) (N (t z)))
      (b : Basis (Fin r) (Z.𝒪 z) ((S₁).mod z)),
      let w := (S₁).subtype z ∘ b
      IsUnit (coords π hN t B q z (minor ℓ)) ∧
      (∀ k l, evBC (t.map𝒪.isBC_unitMod N z) (ℓ l) (w k) = if k = l then 1 else 0) ∧
      (∀ k, t.map𝒪.pullHom θ z (w k) = 0) ∧
      ∀ g : Fin r → Dual (X.𝒪 (t z)) (N (t z)),
        coords π hN t B q z (minor g) = coords π hN t B q z (minor ℓ) *
          (Matrix.of fun k l ↦ evBC (t.map𝒪.isBC_unitMod N z) (g l) (w k)).det := by
  obtain ⟨ℓ,w,hd,hw,hθ,hg⟩ := hz
  let x := t z
  let σ : X.𝒪 x →+* Z.𝒪 z := t.mapOs z
  let s : Z.𝒪 z := cartierSection (I.comap t) z
  let h := t.map𝒪.isBC_unitMod N z
  let : IsDomain (Z.𝒪 z) := inferInstanceAs (IsDomain (Z.Os z))
  let := (hN x).free
  let := (hN x).finite
  let α : E x →+ t.map𝒪.pullMod N z :=
    (t.map𝒪.unitMod N z).toAddMonoidHom.comp (j x).toAddMonoidHom
  let d (v : Fin r → E x) : X.𝒪 x := detMap π hE hr x (Wedge.wedge (X.𝒪 x) r v)
  have det (v : Fin r → E x) (g : Fin r → Dual (X.𝒪 x) (N x)) :
      (Matrix.of fun k l ↦ evBC h (g l) (α (v k))).det = σ (d v) * s * coords π hN t B q z (minor g) := by
    change (Matrix.of fun k l ↦ evBC h (g l) (t.map𝒪.unitMod N z (j x (v k)))).det = _
    simp only [evBC_apply]
    exact (coord_det π hN hE hr j t B q I he z v g).symm
  obtain ⟨v,hv⟩ := nonzero_tuple π hE hr x
  have hn : σ (d v) ≠ 0 := fun a ↦ hv (map_inj t z (a.trans (map_zero σ).symm))
  have hs : s ≠ 0 := nonZeroDivisors.ne_zero ((cuts_cartier hc).regular hc z)
  obtain ⟨hα,a,u,m,ha,hm⟩ := span_control h ℓ w hw α hr0
    ⟨v,by rw [det]; exact mul_ne_zero (mul_ne_zero hn hs) hd.ne_zero⟩
    (fun y g ↦ by rw [det,det,hg g,← mul_assoc])
  have hf := (t.map𝒪.isBC_unitMod E).ft hE
  have hb := (t.map𝒪.isBC_unitMod N).vb hN
  have hmem (k) : w k ∈ (S₁).stalk z := by
    apply (mem_saturation_iff (J₁) hf hb.fp z _).mpr
    refine ⟨a,ha,?_⟩
    rw [hm]
    apply Submodule.sum_mem
    intro j' _
    exact Submodule.smul_mem _ _ ⟨t.map𝒪.unitMod E z (u j'), t.map𝒪.pullHom_unitMod j z _⟩
  let e := evBC h ∘ ℓ
  have hp : (proj w e).comp ((J₁) z) = (J₁) z := by
    apply (t.map𝒪.isBC_unitMod E z).ext
    intro y
    rw [LinearMap.comp_apply,t.map𝒪.pullHom_unitMod]
    exact hα y
  have hpr (y : (S₁).mod z) : proj w e ((S₁).subtype z y) = (S₁).subtype z y := by
    have := (hb z).free
    obtain ⟨c,hc',p,hep⟩ := (mem_saturation_iff (J₁) hf hb.fp z _).mp y.property
    have h' := DFunLike.congr_fun hp p
    rw [LinearMap.comp_apply,hep,map_smul] at h'
    exact (smul_right_injective _ hc') h'
  let b : Fin r → (S₁).mod z := fun k ↦ ⟨w k,hmem k⟩
  have hli : LinearIndependent (Z.𝒪 z) b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc' l
    have h' := congrArg ((evBC h (ℓ l)).comp ((S₁).subtype z)) hc'
    simp only [map_sum,map_smul,map_zero,LinearMap.comp_apply] at h'
    change ∑ k, c k • evBC h (ℓ l) (w k) = 0 at h'
    simpa [hw] using h'
  have hsp : ⊤ ≤ Submodule.span (Z.𝒪 z) (Set.range b) := by
    intro y _
    have hy : y = ∑ k, e k ((S₁).subtype z y) • b k := by
      apply (S₁).subtype_injective z
      rw [map_sum]
      simp only [map_smul]
      exact (hpr y).symm.trans (proj_apply _ _ _)
    rw [hy]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  refine ⟨ℓ,Basis.mk hli hsp,?_⟩
  simp only [Basis.coe_mk]
  exact ⟨hd,hw,hθ,hg⟩

#print axioms strict_basis
end Positive.Active.Deng.Higher52
end
