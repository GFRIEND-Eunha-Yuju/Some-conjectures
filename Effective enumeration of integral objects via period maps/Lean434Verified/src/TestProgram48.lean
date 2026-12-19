import TestProjective48Tower
import TestProjective47Surface

/-! # From nodewise projective models after extension to the fixed program

The extension and the entire projective model may depend on the arithmetic
node. They are hypotheses for termination, never part of the input word.
On a normal complex base of dimension at most two, normalization deals with
all but the persistent-curve alternative of `normalized_or_surface`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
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

section Nodes
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}

/-- Exactly the nodes of Definition 3.1, with the extension chosen inside the quantifiers. -/
def ProjectiveNodes (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z → ProjectiveModel.AfterExtension D α z

/-- Containing a whole surface component of the generic fibre selects the node.
The model is required for all of `Z`, not just that component. -/
def ProjectiveSurfaceNodes (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z → topologicalKrullDim Z = 2 →
    (∃ C ∈ irreducibleComponents (pullback b D.p : Scheme.{0}),
      topologicalKrullDim ↥C = 2 ∧ C ⊆ range (pullback.lift z α e)) →
    ProjectiveModel.AfterExtension D α z

variable [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

/-- The closed immersion supplies both relative hypotheses of descent. -/
theorem certificate_of_after_extension {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    (hw : ProjectiveModel.AfterExtension D α z) : HasAtlasCertificate D α z := by
  have := node_isAffineHom e
  obtain ⟨_,hft,_⟩ := node_affine_finiteType e
  exact ProjectiveModel.AfterExtension.descend e hw

theorem condition_of_projective_nodes (hw : ProjectiveNodes D b) : CertificateCondition D b := by
  intro Z z α e hc hr pos hs
  exact certificate_of_after_extension e (hw Z z α e pos hs)

variable [NumberField K] {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]

theorem condition_of_persistent_surface_nodes (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J)
    (hw : PersistentCurve J → ProjectiveSurfaceNodes D b) : CertificateCondition D b := by
  intro Z z α e hc hr pos hs
  rcases normalized_or_surface ρ P hn hd hp e pos hs with ok | ⟨hz,bad,hcomp⟩
  · exact ok.forget
  · exact certificate_of_after_extension e (hw bad Z z α e pos hs hz hcomp)
end Nodes

section Chart
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

include T in
theorem chart_of_projective_nodes (hw : ProjectiveNodes D b) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  exact condition_of_projective_nodes hw

variable [NumberField K]

theorem chart_of_persistent_surface_nodes (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
    (PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) → ProjectiveSurfaceNodes D b) →
    CertificateCondition D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  exact condition_of_persistent_surface_nodes ρ (RelativeDiagonal.scalarAtlas D _) (normal_reduction hn) hd
end Chart

section Program
-- Keep the original representation, places, stack tests and chart in their input order.
variable (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
  (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
  (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
  (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
  (rep : PlaceRaw.Represents c K rows v p q E unitCode invCode)
  (S : Finset (FinPlace K)) (h : Presents S rows)
  (D : Atlas (placeOpen K (products rows)).toScheme)
  (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
  [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
  [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
  (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  (T : Chart D U A B d w k)
include rep

/-- Arbitrary dimension; no normality, integrality or period hypothesis. -/
theorem program_of_projective_nodes :
    letI := coefficients T
    ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
      (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
        (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
        (fun j => readJoin T.l d (p j))),
    letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
      (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
    ProjectiveNodes D h.generic →
    ∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE hw
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (chart_of_projective_nodes T h.generic hw)

/-- The persistent-curve alternative on a normal complex base of dimension ≤ 2.
Neither the generic fibre nor any arithmetic node has to be integral. -/
theorem program_of_persistent_surface_nodes :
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
    (PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
      ProjectiveSurfaceNodes D h.generic) →
    ∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro hn hd hp hw
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (chart_of_persistent_surface_nodes T h.generic ρ hn hd hp hw)
end Program

#print axioms certificate_of_after_extension
#print axioms condition_of_projective_nodes
#print axioms condition_of_persistent_surface_nodes
#print axioms chart_of_projective_nodes
#print axioms chart_of_persistent_surface_nodes
#print axioms program_of_projective_nodes
#print axioms program_of_persistent_surface_nodes
end Positive.TheoremSix.Isolated.Normal46
end
