import TestVanish57Marked

/-! Trace a failure of the original machine all the way to its own resolved
complex atlas. Neither the input predicate nor the machine is changed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut Isolated.Normal50
open Positive.Point57 Q478.Discrepancy56 OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Geo

/-- A counterexample with the original code, chart, stack, equations and embedding.
It is outside both previously solved classes. The answer really fails on this input. -/
def ChartLogFailure (g : PlaceRaw.Input →. Reply) : Prop :=
  ∃ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) (_ : NumberField K) (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      (_ : F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme))
      (_ : ∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X))
      (t : Tests F D) (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B) (_ : Algebra U A)
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∃ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∃ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
        (¬ isolatedOrQuotient J) ∧ AtlasLogLoss J ∧
          ¬ ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

/-- The answer failure, the period promise and the projection to the bad log
model all belong to one and the same chart. In particular this is an iff for
`ChartLogFailure`, not an assertion that every geometric loss breaks the machine. -/
theorem failure_iff_chartLogFailure {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) :
    (¬ EnumeratesAfterResolution.{u,v} g isolatedOrKlt) ↔ ChartLogFailure.{u,v} g := by
  constructor
  · intro fail
    by_contra none
    apply fail
    intro c K nf rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B cu ca cb alg T
    let := coefficients T
    intro hv H
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    intro hq hE lift
    obtain ⟨ρ,hp,hcase⟩ := lift
    let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
    let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
    by_contra wrong
    have outside : ¬ isolatedOrQuotient J := fun good ↦ wrong
      (program hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
        ⟨ρ,hp,good⟩)
    obtain ⟨hn,hk⟩ := hcase.resolve_left (fun dim ↦ outside (Or.inl dim))
    have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
      ChartFiniteType.fiber_affine T _
    have no : ¬ Nonempty (RealLocalLift.{0} J) := by
      rintro ⟨L⟩
      obtain ⟨ha,hft⟩ := node_projection_of_chart T
      have := chart_qc T
      have := chart_qs T
      exact wrong (hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
        (condition_of_local_lift ρ L))
    exact none ⟨c,K,nf,rows,d,w,k,r,v,p,q,E,unitCode,invCode,rep,S,h,D,F,stk,grp,t,
      U,A,B,cu,ca,cb,alg,T,hv,H,hq,hE,ρ,outside,atlasLogLoss_of_noLift hn hk hp no,wrong⟩
  · rintro ⟨c,K,nf,rows,d,w,k,r,v,p,q,E,unitCode,invCode,rep,S,h,D,F,stk,grp,t,
      U,A,B,cu,ca,cb,alg,T,hv,H,hq,hE,ρ,_,loss,wrong⟩ ok
    exact wrong (ok c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
      ⟨ρ,loss.spec.1,loss.spec.2.1⟩)

theorem ChartLogFailure.logLoss {g : PlaceRaw.Input →. Reply} (bad : ChartLogFailure.{u,v} g) :
    LogLoss := by
  obtain ⟨c,K,nf,rows,d,w,k,r,v,p,q,E,unitCode,invCode,rep,S,h,D,F,stk,grp,t,
    U,A,B,cu,ca,cb,alg,T,hv,H,hq,hE,ρ,_,loss,_⟩ := bad
  exact loss.spec.2.2.2

theorem program_or_logLoss {g : PlaceRaw.Input →. Reply} (hg : EnumeratesWithCertificates.{u,v} g) :
    EnumeratesAfterResolution.{u,v} g isolatedOrKlt ∨ LogLoss := by
  by_cases ok : EnumeratesAfterResolution.{u,v} g isolatedOrKlt
  · exact Or.inl ok
  exact Or.inr ((failure_iff_chartLogFailure hg).mp ok).logLoss

/-- Same machine and exact earlier outputs. `LogLoss` is an obstruction,
not an extra input promise. The marked iff above applies to this very `g`. -/
theorem enumeration_or_logLoss (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,0} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedOrQuotient ∧
      (EnumeratesAfterResolution.{u,v} g isolatedOrKlt ∨ LogLoss) := by
  obtain ⟨g,hg,hc,he,hl,hq⟩ := enumeration.{u,v} h
  exact ⟨g,hg,hc,he,hl,hq,program_or_logLoss he⟩

#print axioms ChartLogFailure
#print axioms failure_iff_chartLogFailure
#print axioms ChartLogFailure.logLoss
#print axioms program_or_logLoss
#print axioms enumeration_or_logLoss
#check enumeration_or_logLoss
end Positive.TheoremSix.Descent56
