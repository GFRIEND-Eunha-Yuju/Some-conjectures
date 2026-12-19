import DengGramExtra
import DengProjectedWeight

/-! # Projected determinant metric on a smaller open

Only the projected rank on the complement of `F` enters the proof.  The
marked variation is unchanged on the original sheet.  No positivity of the
restriction of the inverse determinant to the extra strata is inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular.GramBound
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler BlockRead GramImage
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 500000
set_option autoImplicit false
open GradedFrame
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P Q : R.bundle.Sub} (a : P ≤ Q)
section Marked
variable [IsIntegral Z.X] [Smooth Z.π] {E N L K : ModSh.{0,0,0} Z.X.𝒪}
    {l t r : ℕ} {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Z.ratPt)} {d : AnalyticMaps A K}
    {θ : N.Hom (L.tensor K)} (W : Matched A d t θ) (u : (A W.index).Hom (subquotient a))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {U : Type} (m : U → Model V) (p : ℤ)
    (j : E.Hom N) (S : N.Sub) (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
local notation "J₁" => projectedRead R a u
local notation "g₀" => plucker Z.π hE hr hN j
local notation "φ₀" => weight W.u (J₁) (g₀)
local notation "A₀" => (detLine Z.π hE hr)⁻¹


variable {F : Set Z.X}

/-- The same readout defines the weight before and after excising an
exceptional divisor. The slow estimate uses regular sections on the ambient
space, so no regularity of the image at rank-drop points is required. -/
theorem projected_weight_extra (i : D ⊆ F) (hf : IsClosed F) (hfc : (boundaryIdeal F).IsCartier)
    (hj : j.range = S) (hk : S ≤ θ.ker)
    (hi : ∀ x : Off D, x.val.val.support ∉ F → r ≤ finrank ℂ (fibreSpan W.u (J₁) S x))
    (hm : ∀ x : Off D, MarkedAt m x p (outgoing A d W.index)
      (fun z v w ↦ inner ℂ ((J₁) z v) ((J₁) z w))) :
    (∀ y : Z.ratPt, y.val.support ∉ F → Good (frames (Z.holLine cxPt A₀)) (φ₀) y) ∧
      SlowAtEdge F (A₀) (φ₀) := by
  have cols := fun (x : Off D) (hx : x.val.val.support ∉ F) ↦
    MarkedAt.columns m W (J₁) j S R.snc.isClosed hj (hi x hx) (hm x)
  have hp (x : Off D) (hx : x.val.val.support ∉ F) : 0 < density W.u (J₁) (g₀) x 1 := by
    obtain ⟨_,v,_,hc⟩ := cols x hx
    exact (frame_of_columns W.u (J₁) (g₀) x (volume hE hr v)
      (density_volume j W.u (J₁) hE hr hN v x) hc).2
  refine ⟨?_,slowAtEdge_extra W.u (J₁) (g₀) i R.snc.isClosed R.snc.isCartier hf hfc
    (fun _ b _ hv ↦ readAlong_slow R Q.subtype (GradedFrame.project a)
      (ModSh.Sub.inclusion a).range.mkQ_surjective u hv b) hp⟩
  intro y hy
  let x : Off D := ⟨y,fun hd ↦ hy (i hd)⟩
  obtain ⟨_,v,hv,hc⟩ := cols x hy
  exact (gramAt_of_section_extra W.u (J₁) (g₀) i hf hp x hy (volume_reg hE hr hv)
    (density_volume j W.u (J₁) hE hr hN v) hc).good hk

#print axioms projected_weight_extra
end Marked
end Positive.Active.Deng.SatSingular.GramBound
end
