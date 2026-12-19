import PositiveWordOpen
import PositiveRamifiedOpen
import PositiveNormalStep
import PositiveNormSmooth
import PositiveNormCover
import PositiveNNNormal
import PositiveInvariantSmooth

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry
open Q478.Cover
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

def WordStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (E : Set Y.X),
      NC Y.π E ∧ Big (logCanonical Y.π E) ∧
      ∃ (l r d b : ℕ) (j : Fin r → ℕ) (k : Fin l → ℕ)
        (gen : ∀ i : Fin r, Fin (j i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow),
        ∀ Q, WordOpen (D := D) (normMap W U) a U Y E T Q

theorem normal_of_word (step : WordStep D) : NormalStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  obtain ⟨Y,hsY,hiY,E,h,hb,l,r,d,b,j,k,gen,arrow,T,ho⟩ :=
    step W a hred hd hx hc U hu hi hs hy hn he
  exact cover_of_word (D := D) (normMap W U) a U Y h hb gen arrow T ho

#print axioms normal_of_word
end
end Positive
