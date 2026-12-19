import TestHigher52Bundle

/-! Comparing the determinant of the strict subbundle to the divided target. -/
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

/-- Even over a non-DVR the primitive determinant takes a unit value
on every honest basis. Only the source stalk is required to be free. -/
theorem det_basis_unit (x : X) (b : Basis (Fin r) (X.𝒪 x) (E x)) :
    IsUnit (show X.𝒪 x from detMap π hE hr x (Wedge.wedge (X.𝒪 x) r b)) := by
  let f : Wedge (X.𝒪 x) r (E x) →ₗ[X.𝒪 x] X.𝒪 x := detMap π hE hr x
  apply detMap_primitive π hE hr x
  intro v
  change f (Wedge.wedge (X.𝒪 x) r b) ∣ f v
  induction v using Wedge.induction with
  | zero => rw [map_zero]; exact dvd_zero _
  | add _ _ ha hb => rw [map_add]; exact dvd_add ha hb
  | smul c _ ha => rw [map_smul,smul_eq_mul]; exact dvd_mul_of_dvd_right ha c
  | ι v =>
    refine ⟨b.det v,?_⟩
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b
      (f.compAlternatingMap (Wedge.wedge (X.𝒪 x) r))) v

section Linear
variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]

theorem det_by_dual (f : Wedge A r V →ₗ[A] A) (b : Basis (Fin r) A V)
    (e : Fin r → Dual A V) (h : ∀ k l, e l (b k) = if k = l then 1 else 0)
    (v : Fin r → V) : f (Wedge.wedge A r v) =
      (Matrix.of fun k l ↦ e l (v k)).det * f (Wedge.wedge A r b) := by
  have he (l) : e l = b.dualBasis l := by
    apply b.ext
    intro k
    rw [h,Basis.dualBasis_apply_self]
  have hm : (Matrix.of fun k l ↦ e l (v k)).transpose = b.toMatrix v := by
    ext k l
    rw [Matrix.transpose_apply,Matrix.of_apply,he,Basis.dualBasis_apply,Basis.toMatrix_apply]
  rw [← Matrix.det_transpose,hm,← Basis.det_apply,mul_comm]
  exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b
    (f.compAlternatingMap (Wedge.wedge A r))) v
end Linear

variable [Smooth (t ≫ π)]
local notation "d₁" => detMap π hE hr
local notation "α₁" => toSaturation (J₁)

omit [IsDominant t] [QuasiCompact t] in
/-- After dividing by the full fixed part, the determinant of the actual
map into the strict transform differs from the original one by a unit.
The same unit works for *every* tuple in the source stalk. -/
theorem compare_at (hF : (S₁).mod.FT) (hr' : genericRank (S₁).mod = r)
    (θ : N.Hom P) (I : X.IdealSheafData)
    (he : ∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w))
    (z : Z) (hz : StrictAt π hN j t B q θ z) :
    ∃ u : Z.Os z, IsUnit u ∧ ∀ v : Fin r → E (t z),
      (t.mapOs z ((d₁) (t z) (E.wedgeSh r (t z) v)) * cartierSection (I.comap t) z) * u =
        detMap (t ≫ π) hF hr' z ((S₁).mod.wedgeSh r z (fun k ↦ (α₁) z (t.map𝒪.unitMod E z (v k)))) := by
  obtain ⟨ℓ,b,hd,hw,_⟩ := hz
  let f : Wedge (Z.𝒪 z) r ((S₁).mod z) →ₗ[Z.𝒪 z] Z.𝒪 z := detMap (t ≫ π) hF hr' z
  let e := fun l ↦ (evBC (t.map𝒪.isBC_unitMod N z) (ℓ l)).comp ((S₁).subtype z)
  refine ⟨_,hd.mul (det_basis_unit (t ≫ π) hF hr' z b),fun v ↦ ?_⟩
  let c := fun k ↦ (α₁) z (t.map𝒪.unitMod E z (v k))
  have hev (k l) : e l (c k) = t.mapOs z (ℓ l (j (t z) (v k))) := by
    change evBC (t.map𝒪.isBC_unitMod N z) (ℓ l) ((J₁) z (t.map𝒪.unitMod E z (v k))) = _
    rw [t.map𝒪.pullHom_unitMod,evBC_apply]
    rfl
  have hdet := det_by_dual f b e hw c
  simp only [hev] at hdet
  let d : Z.𝒪 z := t.mapOs z ((d₁) (t z) (E.wedgeSh r (t z) v)) * cartierSection (I.comap t) z
  change d * (coords π hN t B q z (minor ℓ) * f (Wedge.wedge (Z.𝒪 z) r b)) = f (Wedge.wedge (Z.𝒪 z) r c)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * f (Wedge.wedge (Z.𝒪 z) r b))
    (coord_det π hN hE hr j t B q I he z v ℓ)).trans hdet.symm)

#print axioms det_basis_unit
#print axioms compare_at
end Positive.Active.Deng.Higher52
end
