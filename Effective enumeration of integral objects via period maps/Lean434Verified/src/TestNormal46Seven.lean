import TestNormal46Base

/-! # §7 and the actual Theorem 6.1 input, up to one geometric alternative

The alternative is entirely about the original complex surface. It contains
no arithmetic certificates, chosen finite quotient, or groupoid lifts. It is
a necessary condition for failure, not a counterexample to enumeration. -/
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

/-- A single singular point of the actual complex base, with a nontrivial
exceptional curve on *every* resolution, including the intrinsic resolution. -/
def PersistentCurve {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop :=
  topologicalKrullDim R.U = 2 ∧ topologicalKrullDim J.reduced.obj.X = 2 ∧
  (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ.Finite ∧
  ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧ CurveAt J x

section Certificates
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]

theorem certificates_or_curve (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) :
    CertificateCondition D b ∨ PersistentCurve J := by
  cases hp with
  | resolved hr hi hf ha hl =>
    rcases certificates_or_exceptional ρ hn hd P hr hi hf ha hl with ok | fail
    · exact Or.inl ok
    obtain ⟨_,_,_,_,_,_,_,_,_,Q,bad⟩ := fail
    obtain ⟨x,hx,no⟩ := bad.centre
    have h := (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite
    have eq := dim_of_singular (I := J.reduced) hn (h.trans hd) hx
    exact Or.inr ⟨le_antisymm hd (eq.ge.trans h),eq,(isolated J hn hd).1,x,hx,
      curve_of_no_flag hn hd hr hi hl no⟩
end Certificates

section Chart
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- There is no additional hypothesis on the source and target maps. -/
theorem chart_or_curve (ρ : K →+* ℂ) (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
      CertificateCondition D b ∨ PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  exact certificates_or_curve ρ (RelativeDiagonal.scalarAtlas D _) (normal_reduction hn) hd
end Chart

/-- The original encoding, fixed program and exact unique answer. A failed
run would force the indicated geometry at the *given* complex place. -/
theorem program_or_curve :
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
      (∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l) ∨
        PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro hn hd hp
  exact (chart_or_curve T h.generic ρ hn hd hp).imp_left
    (program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE)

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

/-- §7 without taking a chart, equations, program input or resolution as data. -/
theorem finite_or_curve (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2) :
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) ∨
      PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp
  refine (program_or_curve.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE ρ hn hd hp).imp_left ?_
  rintro ⟨_,a,_⟩
  exact a.finite

/-- Only dimension two, with a persistent exceptional curve, remains below
three. The period hypothesis is exactly the original after-resolution one. -/
theorem three_or_curve (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U) :
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory) →
    3 ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ∨
      PersistentCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) := by
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp hinf
  by_cases hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2
  · exact Or.inr ((finite_or_curve h D F t ρ hn hd hp).resolve_left (not_finite_iff_infinite.mpr hinf))
  left
  generalize topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U = d at hd ⊢
  obtain ⟨n,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (lt_of_not_ge hd))
  have hn' : (2 : ℕ∞) < n := WithBot.coe_lt_coe.mp (by simpa using lt_of_not_ge hd)
  have h3 : (3 : ℕ∞) ≤ n := by
    exact (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mpr hn'
  simpa using (WithBot.coe_le_coe.mpr h3 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ↑n)
end Seven

#print axioms certificates_or_curve
#print axioms chart_or_curve
#print axioms program_or_curve
#print axioms finite_or_curve
#print axioms three_or_curve
end Positive.TheoremSix.Isolated.Normal46
end
