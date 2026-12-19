import CurveModification
import EffectiveEligible

/-! # Proper modifications of curve atlases in the enumeration criterion

The source of each modification has dimension at most one. The scheme, the
open and the cover need no affineness or finiteness assumptions on the
modification. The map on the cover still obeys the chart equivariance laws.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive.Modification
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
variable {r : ℕ}
open CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry
def CurveCover {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) : Prop :=
  ∃
    (X V N : Scheme.{0})
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (_ : IsProper p) (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    topologicalKrullDim N ≤ 1 ∧ Dense (p ⁻¹' (O : Set Z)) ∧
    Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    ∃ (W : SchFT qbar) (_ : Smooth W.π) (_ : IsProjective W.π)
      (_ : GeometricallyIrreducible W.π) (_ : IsIntegral W.X) (g : X ⟶ W.X) (_ : IsDominant g) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
      0 < topologicalKrullDim W.X ∧ Big (canonical W.π) ∧
      g ≫ W.π = (j ≫ q ≫ p ≫ ι) ≫ scalarProjection U ∧
      a = (j ≫ q ≫ p ≫ ι) ≫ chartProjection T ∧
      h ≫ a = pullback.fst D.t a ≫ D.s ∧
      h ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) =
        pullback.snd D.t a ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) ∧
      h ≫ g = pullback.snd D.t a ≫ g

def CoversCurves : Prop :=
  ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z],
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    CurveCover T ι

omit [GroupoidLaws D] in
theorem algebraic_of_curves [Algebra (𝓞 K) U]
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r))
    (hc : CoversCurves T) : CoversAlgebraic T := by
  intro Z ι hι hred hi hsat
  obtain ⟨X,V,N,j,hj,q,hq,het,p,hp,O,hO,hd,hdense,hr,rest⟩ := hc Z ι hi hsat
  have := tensor_noetherian Q
  have : AlgebraicGeometry.IsNoetherian (Sp (qbar ⊗[ℤ] U)) := by
    change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of (qbar ⊗[ℤ] U)))
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ ι)
  have := QuasiCompact.compactSpace_of_compactSpace (p ≫ ι)
  have : AlgebraicGeometry.IsNoetherian N := ⟨⟩
  have hfin := finite_of_curve p O hd hdense
  have hZ : IsAffine Z := isAffine_of_isAffineHom ι
  have hN : IsAffine N := isAffine_of_isAffineHom p
  have hV : IsAffine V := isAffine_of_isAffineHom q
  exact ⟨X,V,N,hV,hN,j,hj,q,hq,het,p,hfin,O,hO,hr,rest⟩

#print axioms algebraic_of_curves
end
end Positive.Modification
