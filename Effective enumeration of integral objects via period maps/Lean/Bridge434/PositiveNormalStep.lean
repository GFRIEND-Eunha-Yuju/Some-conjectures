import PositiveNormSmooth
import PositiveNormCover
import PositiveNNNormal
import PositiveInvariantSmooth

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

def NormalStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
  ∀ (W : SchFT ℂ) (a : W.X ⟶ D.U),
    AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
    HasAction D a W.π → IsClosedImmersion (prod.lift W.π a) →
    ∀ (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization],
    U = W.π.smoothLocus → IsDominant U.ι → Smooth (U.ι ≫ W.π) →
    HasAction D (U.ι ≫ a) (U.ι ≫ W.π) →
    nnNormal U.ι.normalization →
    (∃ h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization, Etale h ∧
      h ≫ U.ι.fromNormalization ≫ W.π =
        pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π ∧
      h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s) →
    CoverOnNormal (D := D) W _ (normMap W U) a U

theorem period_of_normal (step : NormalStep D) : PeriodStep D := by
  intro Z a u W hred hd hx hc
  let b := (Z.cart u).hom ≫ a
  obtain ⟨U,hu,hi,hs,hq⟩ := smooth_open_data W
  have hf := nf_fromNormalization U.ι W.π
  have hy : HasAction D (U.ι ≫ b) (U.ι ≫ W.π) := by
    obtain ⟨h,he,hπ,ha⟩ := action_etale (D := D) hx
    rw [hu]
    exact action_smooth (D := D) h hπ ha
  apply complex_of_norm (D := D) Z a U
  exact step W b hred hd hx hc U hu hi hs hy (nn_normalization W.π U.ι)
    (norm_action_etale (D := D) b W.π U.ι hx hy)

#print axioms period_of_normal
end
end Positive
