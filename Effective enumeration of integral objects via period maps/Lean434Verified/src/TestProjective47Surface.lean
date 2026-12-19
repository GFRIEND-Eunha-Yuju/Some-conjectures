import TestNormal46Nodes
import TestProjective47Coordinates

/-! # §6–7: arithmetic for the full surface from one projective window

Only the full two-dimensional generic node needs a projective model. Its
complex window may be given in any cartesian presentation, and may use a
place different from the one with the finite-fibre period map. No model of
the finite étale cover, no hyperplane section and no effective coordinates
are inputs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Res Q478.Res.Glue Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.TheoremSix.Isolated.Normal46
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut

section GenericProjective
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} [NumberField K]
  {D : Atlas S} {b : Sp K ⟶ S}

/-- An ordinary projective morphism, its equivariance and its algebraic
complex window. In particular, the complex window is on the entire model. -/
def GenericWindow (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  let z := pullback.fst b D.p
  let a := pullback.snd b D.p
  ∃ (A : AtlasAction D a z) (N : Scheme.{0}) (p : N ⟶ pullback b D.p) (_ : IsProjective p)
    (B : AtlasAction D (p ≫ a) (p ≫ z)) (_ : B.Equivariant A p)
    (O : (pullback b D.p : Scheme.{0}).Opens) (_ : A.Saturated O) (_ : Dense (O : Set (pullback b D.p : Scheme.{0})))
    (_ : IsIso (p ∣_ O)) (σ : K →+* ℂ) (Y : Scheme.{0}) (v : Y ⟶ N) (π : Y ⟶ Sp ℂ)
    (c : Y ⟶ D.U) (C : AtlasAction D c π) (_ : IsPullback v π (p ≫ z) (Sp.map σ))
    (_ : (C.compBase (Sp.map σ)).Equivariant B v), ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ O))

variable [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

theorem GenericWindow.descend (h : GenericWindow D b) :
    HasAtlasCertificate D (pullback.snd b D.p) (pullback.fst b D.p) := by
  obtain ⟨A,N,p,hp,B,he,O,hs,hd,hi,σ,Y,v,π,c,C,s,hv,w⟩ := h
  exact ProjectiveModel.certificate pullback.condition p B he O hs hd hi s hv w

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]

theorem condition_of_projective [AlgebraicGeometry.IsIntegral (pullback b D.p : Scheme.{0})]
    (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J)
    (hw : topologicalKrullDim (pullback b D.p : Scheme.{0}) = 2 → GenericWindow D b) :
    CertificateCondition D b :=
  (condition_iff_generic ρ P hn hd hp).mpr fun eq ↦ (hw eq).descend
end GenericProjective

section Chart
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

variable [AlgebraicGeometry.IsIntegral (pullback b D.p : Scheme.{0})]
theorem chart_of_projective (ρ : K →+* ℂ) (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
      (topologicalKrullDim (pullback b D.p : Scheme.{0}) = 2 → GenericWindow D b) →
      CertificateCondition D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  exact condition_of_projective ρ (RelativeDiagonal.scalarAtlas D _) (normal_reduction hn) hd
end Chart

/-- The fixed program and the original place-sensitive answer. -/
theorem program_of_projective :
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      ∀ (ρ : K →+* ℂ), letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U →
      topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2 →
      SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
      AlgebraicGeometry.IsIntegral (pullback h.generic D.p : Scheme.{0}) →
      (topologicalKrullDim (pullback h.generic D.p : Scheme.{0}) = 2 → GenericWindow D h.generic) →
      ∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro hn hd hp hi hw
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (chart_of_projective T h.generic ρ hn hd hp hw)

section Seven
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D)
include t

variable [AlgebraicGeometry.IsIntegral (pullback h.generic D.p : Scheme.{0})]

theorem finite_of_projective (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2) :
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    (topologicalKrullDim (pullback h.generic D.p : Scheme.{0}) = 2 → GenericWindow D h.generic) →
    Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp hw
  obtain ⟨_,a,_⟩ := program_of_projective.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t
    U A B T hv H hq hE ρ hn hd hp inferInstance hw
  exact a.finite
end Seven

#print axioms GenericWindow.descend
#print axioms condition_of_projective
#print axioms chart_of_projective
#print axioms program_of_projective
#print axioms finite_of_projective
end Positive.TheoremSix.Isolated.Normal46
end
