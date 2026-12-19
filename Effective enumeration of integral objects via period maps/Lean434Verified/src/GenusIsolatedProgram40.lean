import GenusIsolated40

/-! # §6.1: isolated singularities and an independently tested remainder

The embedding used for the algebraic test need not carry the period lift.
Neither embedding nor any geometric witness is an input to the program.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Q478.Res Q478.Res.Glue Positive.Active Positive.PathGeneration
open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.TheoremSix
/-- The isolated-singularity and period hypotheses on the actual complex
chart. Only the resolution is required to carry local horizontal lifts. -/
inductive IsolatedAfterResolution {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | resolved {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
      (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
end Positive.TheoremSix

namespace Positive.Whole
open ConnectedCurve Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep

namespace ConnectedCurve
open CurvePeriod

private theorem discrete_of_finite_closed_points {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {F : Set X} (hc : IsClosed F) (fin : (F ∩ closedPoints X).Finite) : DiscreteTopology F := by
  have he := hc.isClosedEmbedding_subtypeVal
  have := JacobsonSpace.of_isClosedEmbedding he
  apply JacobsonSpace.discreteTopology
  rw [← he.preimage_closedPoints]
  refine Set.Finite.of_injOn ?_ he.injective.injOn fin
  exact fun a ha ↦ ⟨a.property,ha⟩

/-- For the isolation field of `IsolatedAfterResolution.resolved` it is
enough to check finiteness on the singular closed points of the reduction. -/
theorem isolated_of_finite_singular_points {R : Atlas (Sp ℂ)} (J : ComplexAtlas R)
    (fin : (closedPoints J.reduced.obj.X \ (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)).Finite) :
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := discrete_of_finite_closed_points J.reduced.obj.π.smoothLocus.isOpen.isClosed_compl
    (fin.subset (fun _ h ↦ ⟨h.2,h.1⟩))
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- A single finite fibre on *closed points* suffices for quasi-finiteness
at its centre. Here the fibre is closed and Jacobson, not just a finite T₀ space. -/
theorem quasiFiniteAt_of_finite_closed_cut {X B : Scheme.{0}} [JacobsonSpace B]
    (f : X ⟶ B) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x})
    (fin : ((f ⁻¹' {f x}) ∩ closedPoints X).Finite) : f.QuasiFiniteAt x := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hc : IsClosed {f x} := f.closePoints_subset_preimage_closedPoints hx
  have := discrete_of_finite_closed_points (hc.preimage f.continuous) fin
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  rw [← (f.fiberHomeo _).isOpen_image]
  exact isOpen_discrete _

/-- At each closed point, cut the common fibre of the available projections
by one algebraic coordinate. The neighbourhood and coordinate can vary with
the point. No equivariance, positivity or finiteness away from that fibre
is required of the coordinate. -/
def ScalarCuts (R : Atlas (Sp ℂ)) : Prop :=
  ∀ w : R.U, IsClosed {w} → ∃ (U : R.U.Opens) (a : U.toScheme) (t : U.toScheme ⟶ projectiveLine.X),
    U.ι a = w ∧ t ≫ projectiveLine.π = U.ι ≫ R.p ∧
    {b : U.toScheme | U.ι b ∈ joint (fun p : Global R => p) w ∧ t b = t a}.Finite

/-- A chosen family and one global coordinate suffice. The joint fibres of
`p` themselves may be infinite; it is only the extra cuts that are tested. -/
theorem ScalarCuts.of_joint {R : Atlas (Sp ℂ)} {I : Type*} (p : I → Global R)
    (t : R.U ⟶ projectiveLine.X) (ht : t ≫ projectiveLine.π = R.p)
    (fin : ∀ x : R.U, IsClosed {x} → {y ∈ joint p x | t y = t x}.Finite) : ScalarCuts R := by
  intro x hx
  let U : R.U.Opens := ⊤
  let a : U.toScheme := ⟨x,trivial⟩
  refine ⟨U,a,U.ι ≫ t,rfl,by rw [Category.assoc,ht],?_⟩
  apply ((fin x hx).preimage U.ι.isOpenEmbedding.injective.injOn).subset
  rintro b ⟨⟨hb,he⟩,htb⟩
  exact ⟨⟨hb,fun i ↦ he (p i)⟩,htb⟩

/-- Alternatively the projections together with the coordinate need only
separate closed points up to arrows. Finiteness follows from the atlas. -/
theorem ScalarCuts.of_orbits {R : Atlas (Sp ℂ)} [IsSFT R.p] {I : Type*} (p : I → Global R)
    (t : R.U ⟶ projectiveLine.X) (ht : t ≫ projectiveLine.π = R.p)
    (sep : ∀ x y : R.U, IsClosed {x} → IsClosed {y} → (∀ i, (p i).g y = (p i).g x) →
      t y = t x → ∃ r : R.R, R.s r = x ∧ R.t r = y) : ScalarCuts R := by
  have : LocallyQuasiFinite R.s := AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified R.s
  have := AbsoluteAtlas.source_sft R
  apply ScalarCuts.of_joint p t ht
  intro x hx
  apply ((R.s.finite_preimage_singleton x).image R.t).subset
  rintro y ⟨⟨hy,he⟩,hty⟩
  obtain ⟨r,hs,hg⟩ := sep x y hx hy he hty
  exact ⟨r,hs,hg⟩

/-- An immersed curve cannot contain a chain of two strict specializations. -/
private theorem no_chain_in_curve {X Y : Scheme.{0}} (e : Y ⟶ X) [IsPreimmersion e]
    (hd : topologicalKrullDim Y ≤ 1) {x y z : X} (hxy : x < y) (hyz : y < z)
    (hx : x ∈ Set.range e) (hy : y ∈ Set.range e) (hz : z ∈ Set.range e) : False := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  have refl : ∀ {s t : Y}, e s < e t → s < t := by
    intro s t st
    exact lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (e.isEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp st.le)))
      (fun h ↦ st.not_ge (e.continuous.specialization_monotone h))
  have ab := refl hxy
  have bc := refl hyz
  exact bc.not_ge (((curve_order Y).mp hd b).resolve_left (fun h ↦ ab.not_ge (h ab.le)) bc.le)

/-- Work in the reduced closure of the undetected point, inside the chosen
neighbourhood of a closed specialization. All projections are constant there.
The scalar is quasi-finite at that specialization, so its quasi-finite open
contains the entire chain and has dimension at most one. -/
theorem ScalarCuts.residual {R : Atlas (Sp ℂ)} [LocallyOfFiniteType R.p]
    (h : ScalarCuts R) : ResidualCurves R := by
  intro x y z hxy hyz
  by_contra hz
  have := LocallyOfFiniteType.jacobsonSpace R.p
  obtain ⟨w,hwx,hw⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  have wx := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hwx)
  have wy := wx.trans hxy.le
  have wz := wy.trans hyz.le
  obtain ⟨U,a,t,ha,ht,fin⟩ := h w hw
  obtain ⟨Y,j,hj,ej⟩ := exists_closedImmersion_range (U.ι ⁻¹' closure {z})
    (isClosed_closure.preimage U.ι.continuous)
  let k := j ≫ U.ι
  have below (s : Y) : k s ≤ z := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr (ej.le ⟨s,rfl⟩))
  obtain ⟨b,hb⟩ := ej.ge (show a ∈ U.ι ⁻¹' closure {z} from
    show U.ι a ∈ closure {z} by rw [ha]; exact (Scheme.le_iff_specializes.mp wz).mem_closure)
  have eb : k b = w := (congrArg U.ι hb).trans ha
  have cb : IsClosed {b} := by
    rw [← Set.preimage_image_eq {b} k.isEmbedding.injective,Set.image_singleton,eb]
    exact (show IsClosed {w} from hw).preimage k.continuous
  let f := j ≫ t
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ projectiveLine.π) := by rw [ht]; infer_instance
    exact locallyOfFiniteType_of_comp t projectiveLine.π
  have := LocallyOfFiniteType.jacobsonSpace projectiveLine.π
  have hq : b ∈ f.quasiFiniteLocus := by
    apply Scheme.Hom.mem_quasiFiniteLocus.mpr
    apply quasiFiniteAt_of_finite_closed_cut f cb
    apply (fin.preimage j.isClosedEmbedding.injective.injOn).subset
    rintro s ⟨hs,hc⟩
    refine ⟨⟨k.closePoints_subset_preimage_closedPoints hc,fun p ↦ ?_⟩,?_⟩
    · exact (p.constant_below hz (below s)).trans (p.constant_below hz wz).symm
    · exact (show t (j s) = t (j b) from hs).trans (congrArg t hb)
  let V := f.quasiFiniteLocus
  have hd : topologicalKrullDim V.toScheme ≤ 1 :=
    (V.ι ≫ f).dim_le_of_locallyQuasiFinite.trans GenusPencil.line_dim.le
  have lift (v : R.U) (wv : w ≤ v) (vz : v ≤ z) : v ∈ Set.range (V.ι ≫ k) := by
    have hwU : w ∈ U := ha ▸ (show U.ι a ∈ U from a.property)
    have hvU := (Scheme.le_iff_specializes.mp wv).mem_open U.isOpen hwU
    obtain ⟨s,hs⟩ := ej.ge (show (⟨v,hvU⟩ : U.toScheme) ∈ U.ι ⁻¹' closure {z} from
      (Scheme.le_iff_specializes.mp vz).mem_closure)
    have es : k s = v := congrArg U.ι hs
    have bs : b ≤ s := by
      apply Scheme.le_iff_specializes.mpr
      apply k.isEmbedding.isInducing.specializes_iff.mp
      rw [eb,es]
      exact Scheme.le_iff_specializes.mp wv
    have sv := (Scheme.le_iff_specializes.mp bs).mem_open V.isOpen hq
    exact ⟨⟨s,sv⟩,es⟩
  exact no_chain_in_curve (V.ι ≫ k) hd hxy hyz
    (lift x wx (hxy.le.trans hyz.le)) (lift y wy hyz.le) (lift z wz le_rfl)

end ConnectedCurve

section Chart
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Apply the isolated-node argument to the two base changes of the chart. -/
theorem chart_patches_of_isolated_remainder (σ : K →+* ℂ)
    (small : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map σ ≫ b))) (ρ : K →+* ℂ)
    (h : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      IsolatedAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : ComplexPatches D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  obtain ⟨haff,hft⟩ := node_projection_of_chart T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  cases h with
  | resolved dim hr hi hf ha hl =>
    exact patches_of_isolated_remainder ρ (RelativeDiagonal.scalarAtlas D _) σ small dim hr hi hf ha hl

theorem chart_condition_of_isolated_remainder (σ : K →+* ℂ)
    (small : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map σ ≫ b))) (ρ : K →+* ℂ)
    (h : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      IsolatedAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b :=
  chart_condition_of_complex T (chart_patches_of_isolated_remainder T b σ small ρ h)
end Chart

/-- Keep all arithmetic binders of `EnumeratesWithCertificates`, including
source, relations, composition, unit, inverse and the full coefficient kernel.
The two promises concern potentially different complex embeddings. -/
def EnumeratesWithIsolatedRemainder (g : Input →. Reply) (test : Atlas (Sp ℂ) → Prop) : Prop :=
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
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
      (∃ σ : K →+* ℂ, test (RelativeDiagonal.R₀ D (Sp.map σ ≫ h.generic))) →
      (∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        IsolatedAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

/-- All tests implying the residual curve condition work for the same code. -/
theorem EnumeratesWithCertificates.isolated {g : Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) {test : Atlas (Sp ℂ) → Prop}
    (reduce : ∀ {R : Atlas (Sp ℂ)} [IsSFT R.p], test R → ResidualCurves R) :
    EnumeratesWithIsolatedRemainder.{u,v} g test := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨σ,hs⟩ ⟨ρ,lift⟩
  let : IsSFT (RelativeDiagonal.R₀ D (Sp.map σ ≫ h.generic)).p :=
    ChartFiniteType.pullback_sft T _
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (chart_condition_of_isolated_remainder T h.generic σ (reduce hs) ρ lift)

/-- The fixed partial recursive program gives the unique exact answer. -/
theorem theorem_6_1_isolated_remainder :
    EnumeratesWithIsolatedRemainder.{u,v} program.{u,v} ResidualCurves :=
  program_of_condition.isolated (fun h => h)

/-- No residual dimension assumption: only the closed-point scalar cuts
at one place and the isolated resolution data at another. -/
theorem theorem_6_1_isolated_scalar_cuts :
    EnumeratesWithIsolatedRemainder.{u,v} program.{u,v} ScalarCuts :=
  program_of_condition.isolated (fun h => h.residual)

/-- The earlier single-embedding output (including the computed length)
is a specialization, not a restriction on the two-place result. -/
theorem covers_isolated_remainder : CoversSomeEmbedding.{u,v} program.{u,v}
    (fun {R} J => ResidualCurves R ∧ IsolatedAfterResolution J) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,hs,lift⟩
  obtain ⟨l,a,_⟩ := theorem_6_1_isolated_remainder.{u,v} c K rows d w k r v p q E unitCode
    invCode rep S h D F t U A B T hv H hq hE ⟨ρ,hs⟩ ⟨ρ,lift⟩
  exact ⟨l,a.reply,a.toExactList,a.normal,(run_success a.reply).2⟩

/-- One enumerator and its counter before all arithmetic and geometric choices. -/
theorem isolated_remainder_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithIsolatedRemainder.{u,v} g ResidualCurves :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_of_condition,theorem_6_1_isolated_remainder⟩

/-- Both promises are covered simultaneously, with no geometric data passed
as input to the partial recursive enumerator or to its counter. -/
theorem isolated_scalar_cuts_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithIsolatedRemainder.{u,v} g ResidualCurves ∧
      EnumeratesWithIsolatedRemainder.{u,v} g ScalarCuts := by
  obtain ⟨g,hg,hc,he,hr⟩ := isolated_remainder_enumeration.{u,v}
  exact ⟨g,hg,hc,he,hr,he.isolated (fun h => h.residual)⟩

end Positive.Whole
end
