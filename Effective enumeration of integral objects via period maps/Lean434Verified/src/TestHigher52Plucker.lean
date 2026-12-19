import TestHigher52Frame
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.FunctionField

/-! Normalization of the actual torsion-free Plücker arrow. -/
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
variable {X Z : Scheme.{0}} [IsIntegral X] {E N P : ModSh.{0,0,0} X.𝒪}
  {r : ℕ} (π : X ⟶ Sp ℂ) [Smooth π] (hN : N.VB)

/-- Wedge covectors descend through the actual generization quotient. -/
def asForm (x : X) : Dual (X.𝒪 x) (Wedge (X.𝒪 x) r (N x)) →ₗ[X.𝒪 x] kernelForms π hN.fp r x :=
  let b := (torsion (N.exterior r)).liftQ (ModSh.Hom.id _) (GramBound.torsion_le
    (hN.exterior r) (ModSh.Hom.id _))
  (b x).lcomp (X.𝒪 x) (X.𝒪 x)

theorem asForm_surj (x : X) : Surjective (asForm (r := r) π hN x) := by
  intro w
  refine ⟨w.comp ((torsion (N.exterior r)).mkQ x),LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨u,rfl⟩ := (torsion (N.exterior r)).mkQ_surjective x v
  rfl

variable (hE : E.FT) (hr : genericRank E = r) (j : E.Hom N)
local notation "p₁" => pluckerArrow π hE hr hN.fp j
local notation "M₁" => kernelForms π hN.fp r

theorem nonzero_tuple (x : X) : ∃ v : Fin r → E x,
    (show X.𝒪 x from detMap π hE hr x (Wedge.wedge (X.𝒪 x) r v)) ≠ 0 := by
  by_contra! hz
  have h : detMap π hE hr x = 0 := Wedge.ext fun v ↦ hz v
  have : Nontrivial (X.𝒪 x) := inferInstanceAs (Nontrivial (X.Os x))
  exact not_isUnit_zero (detMap_primitive π hE hr x 0 (by intro v; rw [h]; exact dvd_zero _))

variable (t : Z ⟶ X) (B : Z.Line) (q : (t.map𝒪.pullMod (kernelForms π hN.fp r)).Hom B.toMod)

/-- Restrict the divided map to the ambient exterior covectors. -/
def coords (z : Z) : Dual (X.𝒪 (t z)) (Wedge (X.𝒪 (t z)) r (N (t z))) →ₛₗ[show X.𝒪 (t z) →+* Z.𝒪 z from t.mapOs z] Z.𝒪 z :=
  ((q z).comp (t.map𝒪.unitMod M₁ z)).comp (asForm π hN (t z))

/-- The same quotient has split Higgs-killed columns at *all* stalks, and
their determinant computes every divided minor up to the same unit. -/
def SplitAt (θ : N.Hom P) (z : Z) : Prop :=
  ∃ (ℓ : Fin r → Dual (X.𝒪 (t z)) (N (t z))) (w : Fin r → t.map𝒪.pullMod N z),
    IsUnit (coords π hN t B q z (minor ℓ)) ∧
    (∀ k l, evBC (t.map𝒪.isBC_unitMod N z) (ℓ l) (w k) = if k = l then 1 else 0) ∧
    (∀ k, t.map𝒪.pullHom θ z (w k) = 0) ∧
    ∀ g : Fin r → Dual (X.𝒪 (t z)) (N (t z)),
      coords π hN t B q z (minor g) = coords π hN t B q z (minor ℓ) *
        (Matrix.of fun k l ↦ (show Z.𝒪 z from evBC (t.map𝒪.isBC_unitMod N z) (g l) (w k))).det

/-- The undivided formula holds also on every singular input tuple. -/
theorem coord_det (I : X.IdealSheafData)
    (he : ∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w))
    (z : Z) (v : Fin r → E (t z)) (ℓ : Fin r → Dual (X.𝒪 (t z)) (N (t z))) :
    let σ : X.𝒪 (t z) →+* Z.𝒪 z := t.mapOs z
    let d : X.𝒪 (t z) := detMap π hE hr (t z) (Wedge.wedge (X.𝒪 (t z)) r v)
    σ d * (show Z.𝒪 z from cartierSection (I.comap t) z) * coords π hN t B q z (minor ℓ) =
      (Matrix.of fun k l ↦ σ (ℓ l (j (t z) (v k)))).det := by
  intro σ d
  let x := t z
  let w := asForm π hN x (minor ℓ)
  have hpl : d * (show X.𝒪 x from (p₁) x w) = (Matrix.of fun k l ↦ ℓ l (j x (v k))).det := by
    dsimp only [d]
    rw [pluckerArrow_eval,ModSh.Hom.exterior_wedge]
    exact minor_eval ℓ (j x ∘ v)
  rw [mul_assoc]
  change σ d * (show Z.𝒪 z from cartierSection (I.comap t) z *
    (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w))) = _
  rw [he]
  change σ d * σ ((p₁) x w) = _
  rw [← map_mul,hpl,RingHom.map_det]
  rfl

variable [IsIntegral Z] [IsDominant t] [QuasiCompact t]

-- Local proof as in Geo/Cycle/Family.lean, without importing ChowModel.
theorem map_inj (z : Z) : Injective (t.mapOs z) := by
  obtain ⟨U,hz⟩ := Scheme.IdealSheafData.exists_mem_affine (t z)
  apply U.2.stalkMap_injective t z hz
  intro s hs
  have := IsSchemeTheoreticallyDominant.of_isDominant t
  rw [← (X.presheaf.germ _ _ hz).hom.map_zero]
  congr 1
  apply t.app_injective
  apply germ_injective_of_isIntegral Z z hz
  rw [t.germ_stalkMap_apply] at hs
  simpa using hs

theorem split_at [CompactSpace X] (θ : N.Hom P) (hP : P.VB)
    (hθ : ∀ x v, θ x (j x v) = 0) (I : X.IdealSheafData)
    (hi : ∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range ((p₁) x)))
    (hc : (I.comap t).IsCartier)
    (he : ∀ (z : Z) (w : M₁ (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M₁ z w)) = t.mapOs z ((p₁) (t z) w))
    (z : Z) : SplitAt π hN t B q θ z := by
  let s : Z.𝒪 z := cartierSection (I.comap t) z
  have hs := cuts_cartier hc
  let x := t z
  let σ : X.𝒪 x →+* Z.𝒪 z := t.mapOs z
  let : IsDomain (Z.𝒪 z) := inferInstanceAs (IsDomain (Z.Os z))
  let : IsLocalRing (Z.𝒪 z) := inferInstanceAs (IsLocalRing (Z.Os z))
  let f := coords π hN t B q z
  have hu : ∃ w, IsUnit (f w) := by
    obtain ⟨w,hw⟩ := pivot t (p₁) I hi hc z
    obtain ⟨u,rfl⟩ := asForm_surj π hN _ w
    refine ⟨u,(span_le_mul_iff (hs.regular hc z)).mp ?_⟩
    change Ideal.span {_} ≤ Ideal.span {cartierSection (I.comap t) z *
      (show Z.Os z from q z (t.map𝒪.unitMod M₁ z (asForm π hN (t z) u)))}
    rw [he,← hs.stalk,hw]
  obtain ⟨v,hv⟩ := nonzero_tuple π hE hr x
  let d : X.𝒪 x := detMap π hE hr x (Wedge.wedge (X.𝒪 x) r v)
  have hd : σ d ≠ 0 := fun h ↦ hv (map_inj t z (h.trans (map_zero σ).symm))
  have hn : σ d * s ≠ 0 := mul_ne_zero hd (nonZeroDivisors.ne_zero (hs.regular hc z))
  let := (hN x).free
  let := (hN x).finite
  let := (hP x).free
  let := (hP x).finite
  apply frame (σ := σ) (t.map𝒪.isBC_unitMod N z) (t.map𝒪.isBC_unitMod P z)
    (θ x) (t.map𝒪.pullHom θ z) (fun y ↦ t.map𝒪.pullHom_unitMod θ z y) f hu (j x ∘ v)
    (fun k ↦ hθ x _) (σ d * s) hn
  intro ℓ
  exact coord_det π hN hE hr j t B q I he z v ℓ

#print axioms split_at
end Positive.Active.Deng.Higher52
end
