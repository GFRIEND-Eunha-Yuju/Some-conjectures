import DengTerminalSheet
import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom

/-! # Deng, Step 3: a big line in ordinary covariant tensors

Do not choose a global line quotient of the cotangent bundle. A generic
functional on the *whole* tensor power detects a nonzero slice, and a
regular test on this slice gives a global multilinear form on the dual
bundle. No freeness of the outgoing Higgs kernel is required.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ d : ℕ}
  {E M K : ModSh.{0,0,0} X.𝒪} {H T : X.Line}

/-- The actual sheaf dual; evaluation is the usual evaluation on every stalk. -/
abbrev cotDual (hM : M.VB) := hM.fp.ihom X.𝒪.self

/-- `(K ⊗ M) × Mᵛ → K`. In particular the second input can vary regularly. -/
def contractRight (K : ModSh.{0,0,0} X.𝒪) (hM : M.VB) :
    (K.tensor M).Pairing (cotDual hM) K :=
  ((K.tensorRid.toHom.comp ((ModSh.Hom.id K).tensor
    (hM.fp.eval X.𝒪.self).flip.lift)).comp (K.tensorAssoc M (cotDual hM)).toHom).curry

theorem contractRight_tmul (hM : M.VB) (x : X) (a : K x) (b : M x) (f : M x →ₗ[X.𝒪 x] X.𝒪 x) :
    contractRight K hM x (a ⊗ₜ[X.𝒪 x] b) f = f b • a := by
  change TensorProduct.rid (X.𝒪 x) (K x)
    (TensorProduct.map (LinearMap.id : K x →ₗ[X.𝒪 x] K x)
      ((hM.fp.eval X.𝒪.self).flip.lift x) (a ⊗ₜ[X.𝒪 x] (b ⊗ₜ[X.𝒪 x] f))) = _
  rw [TensorProduct.map_tmul, ModSh.Pairing.lift_tmul, TensorProduct.rid_tmul]
  rfl

/-- A twisted section on the left of a pairing gives a map to the twisted
output. There is no regularity requirement on the stalk values `1` of H. -/
def contractCoeff (hM : M.VB) (u : H.toMod.Hom (K.tensor M)) :
    (cotDual hM).Hom (K.twist H⁻¹) where
  stalk x := contractRight K hM x (ModSh.lineCoeff u x)
  good := by
    refine Sheets.map_of_regAt fun x s hs => ?_
    obtain ⟨a,ha⟩ := (H⁻¹).exists_frame' x
    apply ha.tw_iff.mpr
    have hz := ha.tw_iff.mp (ModSh.twRegOn_lineCoeff u (Set.mem_univ x))
    have hp := (contractRight K hM).good.regAt hz hs
    convert hp using 1
    funext y
    exact (LinearMap.congr_fun (map_smul (contractRight K hM y) (show X.𝒪 y from (a⁻¹).val y)
      (ModSh.lineCoeff u y)) (s y)).symm

/-- A form on K pulled through a twisted sheaf morphism in *all* variables.
The target is `L^d ⊗ T`, with no choice of a global frame of L. -/
def twistInputs {B : ModSh.{0,0,0} X.𝒪} {L : X.Line}
    (φ : ModSh.Multi (fun _ : Fin d => K) T.toMod) (g : B.Hom (K.twist L)) :
    ModSh.Multi (fun _ : Fin d => B) (L ^ d * T).toMod where
  stalk x := (φ x).compLinearMap (fun _ => g x)
  good := by
    refine Sheets.map_of_regAt fun x v hv => ?_
    apply LineBundle.toMod_regAt.mpr
    obtain ⟨a,ha⟩ := L.exists_frame' x
    have hp : (L ^ d).RegAt x (a ^ d).val := by
      rw [Units.val_pow_eq_pow_val]
      exact ha.pow d
    rw [hp.line_mul_iff, ← inv_pow, Units.val_pow_eq_pow_val]
    have hr := LineBundle.toMod_regAt.mp (φ.regAt (fun i =>
      ha.tw_iff.mp (g.regAt (ModSh.regAt_pi_iff.mp hv i))))
    refine (congrArg (T.RegAt x) ?_).mp hr
    funext y
    rw [Pi.mul_apply, Pi.pow_apply]
    have he := (φ y).map_smul_univ (fun _ => (a⁻¹).val y) (fun i => g y (v y i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    exact he

variable [IsIntegral X]
local notation "η" => genericPoint X

/-- An arbitrary nonzero tensor is detected by contraction, including when
neither factor has rank one. This only uses bases at the generic point. -/
theorem contractRight_detects (hM : M.VB) {z : (K.tensor M) η} (hz : z ≠ 0) :
    ∃ f : cotDual hM η, contractRight K hM η z f ≠ 0 := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let b := Module.Free.chooseBasis (X.𝒪 η) (K η)
  let c := Module.Free.chooseBasis (X.𝒪 η) (M η)
  by_contra! h
  apply hz
  apply (b.tensorProduct c).repr.injective
  rw [map_zero]
  ext ⟨i,j⟩
  have he (t : K η ⊗[X.𝒪 η] M η) :
      (b.tensorProduct c).repr t (i,j) = b.repr (contractRight K hM η t (c.coord j)) i := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | tmul x y =>
      rw [contractRight_tmul hM η x y (c.coord j)]
      simp [Basis.coord_apply]
  rw [he,h,map_zero]
  rfl

/-- A degree `2b` tensor valued in `H⁻ᵇ`, nonzero already on the diagonal
at the generic point. The test is on K, not on any cotangent quotient. -/
theorem big_tensor_dual (hM : M.VB) (u : H.toMod.Hom (K.tensor M))
    {a : H.toMod η} (hu : u η a ≠ 0)
    (hweak : ∀ v : K η, v ≠ 0 → DiagonalAt H v) :
    ∃ b : ℕ, 0 < b ∧ ∃ ψ : ModSh.Multi (fun _ : Fin (2*b) => cotDual hM) ((H^b)⁻¹).toMod,
      ∃ f : cotDual hM η, ψ η (fun _ => f) ≠ 0 := by
  have hz : ModSh.lineCoeff u η ≠ 0 := by
    intro h
    apply hu
    rw [← ModSh.lineCoeff_apply,h,smul_zero]
  obtain ⟨f,hf⟩ := contractRight_detects hM hz
  obtain ⟨b,hb,φ,hφ⟩ := hweak _ hf
  refine ⟨b,hb,?_⟩
  have eq : (H⁻¹ ^ (2*b) * H^b) = (H^b)⁻¹ := by
    rw [mul_comm 2, pow_mul, inv_pow, sq, mul_assoc, inv_mul_cancel, mul_one]
  let P (L : X.Line) := ∃ ψ : ModSh.Multi (fun _ : Fin (2*b) => cotDual hM) L.toMod,
    ∃ f : cotDual hM η, ψ η (fun _ => f) ≠ 0
  change P ((H^b)⁻¹)
  rw [← eq]
  exact ⟨twistInputs φ (contractCoeff hM u), f, hφ⟩

#print axioms contractRight_detects
#print axioms big_tensor_dual
end Positive.Active.Deng
end
