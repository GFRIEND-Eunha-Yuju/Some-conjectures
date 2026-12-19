import WordCriterion
import CurveCover
import FiniteAtlas

/-! # One finite quotient per normalized chart

The quotient can depend on the log pair. Its choice precedes the model
upstairs. We also give a sufficient test using a transverse loop only for
an order-minimizing component of the pullback of the boundary.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry
open Q478.Cover
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

def SelectedStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
      ∃ (h : NC Y.π E) (hb : Big (logCanonical Y.π E)) (l r d b : ℕ) (j : Fin r → ℕ) (k : Fin l → ℕ)
        (gen : ∀ i : Fin r, Fin (j i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow),
        WordOpen (D := D) (normMap W U) a U Y E T (boundaryImage gen arrow T h hb)

theorem selected_of_word (step : WordStep D) : SelectedStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  obtain ⟨Y,hsY,hiY,E,h,hb,l,r,d,b,j,k,gen,arrow,T,ho⟩ :=
    step W a hred hd hx hc U hu hi hs hy hn he
  exact ⟨Y,hsY,hiY,E,h,hb,l,r,d,b,j,k,gen,arrow,T,ho _⟩

theorem normal_of_selected (step : SelectedStep D) : NormalStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  obtain ⟨Y,hsY,hiY,E,h,hb,l,r,d,b,j,k,gen,arrow,T,ho⟩ :=
    step W a hred hd hx hc U hu hi hs hy hn he
  exact cover_of_selected_word (D := D) (normMap W U) a U gen arrow T h hb ho

section
open Q478.Cover.BoundaryInertia
variable {Y W N : SchFT ℂ} [Smooth Y.π] [IsIntegral Y.X]
    {E : Set Y.X} {U : W.X.Opens} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {l r d b : ℕ} {j : Fin r → ℕ} {k : Fin l → ℕ}
    (gen : ∀ i : Fin r, Fin (j i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow)

theorem normal_cover_of_minimal_path (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (M : BoundaryModel (D := D) p a U Y E)
    (paths : ∀ n, IsLeast (boundaryOrders M.μ.hom E) n →
      ∃ t : BoundaryModel.TransversePath M T (boundaryImage gen arrow T h hb) n,
        word (T t.c) (fun i ↦ t.a i * t.e) ≠ 1) : CoverOnNormal (D := D) W N p a U :=
  cover_of_selected_word (D := D) p a U gen arrow T h hb (M.wordOpen_of_transverse h paths)
end

#print axioms selected_of_word
#print axioms normal_of_selected
#print axioms normal_cover_of_minimal_path
end
end Positive
