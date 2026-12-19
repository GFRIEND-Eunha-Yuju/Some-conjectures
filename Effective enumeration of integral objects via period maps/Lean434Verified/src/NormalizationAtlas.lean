import ComponentQuotient
import NormalActionLaws
import NormalDiagonal
import RestrictedAtlas
import SaturatedPart

/-! # The action atlas on the relative normalization of a node

Both projections are base changes. The lift need only satisfy its two
coordinate equations. We use the normalization isomorphism on a dense
open to obtain the action laws, including étaleness of the source.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.PathGeneration
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
namespace NormAction
variable {S : Scheme.{0}} [S.IsSeparated] (D : Atlas S) {W : SchFT ℂ}
  (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
  [AlgebraicGeometry.IsReduced U.ι.normalization] (a : W.X ⟶ D.U)
  [Mono (prod.lift W.π a)]
local notation "N" => U.ι.normalization
local notation "q" => U.ι.fromNormalization
local notation "n" => q ≫ a
local notation "F" => pullback.fst D.t n
local notation "T" => pullback.snd D.t n
variable (h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization)
  (hb : h ≫ U.ι.fromNormalization ≫ W.π =
    pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π)
  (hs : h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s)

/-- The original action, with objects replaced by the normalization. -/
def atlas : Atlas (Sp ℂ) where
  U := N
  R := pullback D.t n
  p := q ≫ W.π
  s := h
  t := T
  «over» := hb
  finite := normalDiagonal_finite D n (q ≫ W.π) h hb hs
  sourceEtale := norm_action_etale U W.π D a h hb hs
  targetEtale := by infer_instance
  unit := unit D n
  inv := reverse D n h hs
  unit_s := norm_action_unit U W.π D a h hb hs
  unit_t := pullback.lift_snd ..
  inv_s := norm_action_inverse U W.π D a h hb hs
  inv_t := pullback.lift_snd ..
  mul := multiply D n h hs
  mul_s := norm_action_comp U W.π D a h hb hs
  mul_t := pullback.lift_snd ..

local notation "A" => atlas D U a h hb hs
/-- The arrow comparison uses the original arrow projection. -/
abbrev map : (A).R ⟶ D.R := F

theorem target : IsPullback (map D U a h hb hs) (A).t D.t (q ≫ a) :=
  IsPullback.of_hasPullback D.t n

theorem source : IsPullback (map D U a h hb hs) (A).s D.s (q ≫ a) :=
  norm_action_isPullback U W.π D a h hb hs

/-- The normalization is finite over the node. The arrow scheme is
    separated and of finite type by finiteness of the diagonal. -/
def complex : ComplexAtlas A where
  base := (A).p
  compat := (A).over
  objFT := by
    change IsSFT (q ≫ W.π)
    constructor
  arrFT := by
    have hp : IsSFT (A).p := by
      change IsSFT (q ≫ W.π)
      constructor
    have hf : IsFinite (pullback.lift (A).s (A).t (A).over) := (A).finite
    rw [← pullback.lift_fst_assoc (A).s (A).t (A).over]
    constructor

end NormAction

/-- Positive dimension persists under normalization of a dominant open. -/
theorem positive_normalization {W : SchFT ℂ} (U : W.X.Opens) [QuasiCompact U.ι]
    [IsFinite U.ι.fromNormalization] [IsDominant U.ι] (hd : 0 < topologicalKrullDim W.X) :
    0 < topologicalKrullDim U.ι.normalization := by
  have : Surjective U.ι.fromNormalization := coarse_normalization_surjective U
  let g : normScheme W U ⟶ normScheme W U := 𝟙 _
  have : LocallyQuasiFinite g.hom :=
    inferInstanceAs (LocallyQuasiFinite (𝟙 U.ι.normalization))
  exact coarse_positive_dimension (normMap W U) g
    U.ι.fromNormalization.denseRange hd

#print axioms NormAction.atlas
#print axioms NormAction.complex
#print axioms positive_normalization
end Positive.Active
end
