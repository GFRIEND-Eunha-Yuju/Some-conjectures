import TestComponent53Atlas
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Cover Q478.Res Q478.Res.Glue Positive Positive.Active Positive.PathGeneration
open Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44 Positive.TransportAdapter
open NumberField ZeroJoin
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52 HypothesisCut
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

/-- Only a condition on the original arrow scheme. The bisections need not
    act freely and arrows do not have to be rational points. -/
def HasBisectionCover (D : Atlas S) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (B : Bisections D G),
    ∀ r : D.R, ∃ g, r ∈ Set.range (B.sec g)

/-- The same arithmetic action has bad products over *every* number field
    extension, with no restriction placed on the model of the fibre product. -/
def AllBadProducts {Z : Scheme.{0}} {a : Z ⟶ D.U} {z : Z ⟶ Sp K} (A : AtlasAction D a z) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (h : K ≤ F)
    {Y : Scheme.{0}} (v : Y ⟶ Z) (y : Y ⟶ Sp F) [LocallyOfFiniteType y]
    (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom)),
    ProductObstruction (A.baseChange s)

/-- Record strict numerical failure and the dimension bound for the actual patch. -/
def StrictInterval (J : ComplexAtlas R) (n : WithBot ℕ∞) : Prop :=
  ∃ P : ImmersedPatch J, 2 < topologicalKrullDim P.patch.O.X ∧
    topologicalKrullDim P.patch.O.X ≤ n ∧ StrictPatch P

/-- No division into cases depending on a bound on the dimension of the atlas. -/
def DetailedFailure (D : Atlas S) (b : Sp K ⟶ S) (ρ : K →+* ℂ) (J : ComplexAtlas R) : Prop :=
  ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (a : Z ⟶ D.U) (e : z ≫ b = a ≫ D.p)
    (_ : IsClosedImmersion (pullback.lift z a e)) (_ : AlgebraicGeometry.IsReduced Z)
    (hz : LocallyOfFiniteType z) (A : AtlasAction D a z), A.SaturatedConnected ∧
    0 < topologicalKrullDim Z ∧ ¬ HasAtlasCertificate D a z ∧
    2 < topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ∧
    topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ≤ topologicalKrullDim R.U ∧
    (StrictInterval J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) ∨
      (letI := hz; PersistentSingularities A ∧ AllBadProducts A ∧ ¬ HasBisectionCover D))

variable [NumberField K] [GroupoidLaws D]

theorem AllBadProducts.no_cover {Z : Scheme.{0}} {a : Z ⟶ D.U} {z : Z ⟶ Sp K}
    [AlgebraicGeometry.IsReduced Z] [LocallyOfFiniteType z] [IsAffineHom z]
    {A : AtlasAction D a z} (h : AllBadProducts A) : ¬ HasBisectionCover D := by
  rintro ⟨G,hG,fin,B,cover⟩
  let i := Sp.map (IntermediateField.inclusion (le_refl K)).toRingHom
  let u := pullback.fst z i
  let π := pullback.snd z i
  have s : IsPullback u π z i := IsPullback.of_hasPullback z i
  have := isReduced_field_baseChange s
  have : IsAffine (pullback z i) := isAffine_of_isAffineHom π
  exact (B.branches (A.baseChange s) cover).no_product (h K le_rfl u π s)

variable [IsAffineHom D.p] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]

theorem FailingNode.detailed [IsAffine R.U] {ρ : K →+* ℂ}
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (bad : FailingNode D b ρ J) : DetailedFailure D b ρ J := by
  obtain ⟨Z,z,a,e,hc,hr,ft,A,conn,pos,fail,hi,lo,_⟩ := bad
  refine ⟨Z,z,a,e,hc,hr,ft,A,conn,pos,fail,hi,lo,?_⟩
  have := node_isAffineHom e
  rcases (certificate_or_bad_products ρ P dim hp e pos A).resolve_left fail with win | ar
  · exact Or.inl win.strict
  · have all : AllBadProducts A := ar.2
    exact Or.inr ⟨ar.1,all,all.no_cover⟩

omit [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t] in
theorem DetailedFailure.strict {ρ : K →+* ℂ} (h : DetailedFailure D b ρ J)
    (cov : HasBisectionCover D) : StrictInterval J (topologicalKrullDim R.U) := by
  obtain ⟨Z,z,a,e,hc,hr,ft,A,conn,pos,fail,hi,lo,ob⟩ := h
  obtain ⟨P,hp,hq,strict⟩ := ob.resolve_right fun k ↦ k.2.2 cov
  exact ⟨P,hp,hq.trans lo,strict⟩

#print axioms AllBadProducts.no_cover
#print axioms FailingNode.detailed
#print axioms DetailedFailure.strict
end Positive.Whole.Split53
end
