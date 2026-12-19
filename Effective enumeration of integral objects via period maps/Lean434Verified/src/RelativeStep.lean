import RelativeComponent

/-! # Selecting the component and the fibre in §4

The two remaining geometric inputs are isolated below. `OpenQuotients` is
a local existence statement for normal affine groupoids. `FibreEstimates`
concerns actual finite Cartesian comparisons and the resulting sections.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H]
variable {T : SchFT ℂ} {J₀ : ComplexAtlas R₀} {σ : Sp ℂ ⟶ S}

/-- Existence of a geometric quotient on a prescribed dense saturated open,
after shrinking. The open need only be nonempty. -/
def OpenQuotients : Prop :=
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ V : R.U.Opens, Dense (V : Set R.U) → (∀ r, R.s r ∈ V ↔ R.t r ∈ V) →
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (V : Set R.U) ∧ LocalOrbit J v g

/-- Restrict the estimate to atlas morphisms which are finite on both
objects and arrows and Cartesian on targets. -/
def FibreEstimates (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (J₀ : ComplexAtlas R₀)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) : Prop :=
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R) [IsFinite b],
      b ≫ R₀.s = R.s ≫ f.hom → IsPullback b R.t R₀.t f.hom →
      ∀ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
        Nonempty T.X → IsOpenImmersion v.hom → Surjective g.hom → Etale g.hom →
        Smooth O.π → IsQuasiProjective O.π → LocalOrbit J v g →
        IrreducibleSpace O.X → 0 < topologicalKrullDim O.X → DenseRange v.hom →
        LocalSections G H L J f v g

/-- Work with light hypotheses on the chosen part. Finiteness on arrows,
the good open, its density and saturation, and the positive dimension of
the quotient are proved here. -/
theorem ChartData.of_relative_part [IsAffine D.U] {R : Atlas (Sp ℂ)} [GroupoidLaws R]
    (J : ComplexAtlas R) (hp : J.base = R.p) (hconn : SaturatedConnected J)
    (hc : IsClosedImmersion (prod.lift W.π a)) (hσ : W.π ≫ σ = a ≫ D.p)
    [IsFinite p.hom] (hn : nnNormal N.X) (ha : HasAction D (U.ι ≫ a) (U.ι ≫ W.π))
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hd : 0 < topologicalKrullDim R.U) (hdense : Dense ((e ≫ p).hom ⁻¹' (U : Set W.X)))
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (P : RelativeScalarAtlas D σ J₀)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal) (quo : OpenQuotients)
    (est : FibreEstimates G H J₀ L) : ChartData D p a U := by
  have : IsAffine N.X := node_affine hc p
  have hf : IsAffine R.U := isAffine_of_isAffineHom e.hom
  have hn' := nnNormal_of_open e.hom hn
  have : IsFinite (e ≫ p).hom := inferInstanceAs (IsFinite (e.hom ≫ p.hom))
  obtain ⟨f,hfin,_,b,hb,_,hs,pb⟩ := P.finite_comparison J hσ.symm hc (e ≫ p) l tgt src
  have sat := part_good_saturated J (e ≫ p) U ha l tgt.w src
  obtain ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q⟩ := quo R J hp hf hn' hconn hd
    ((e ≫ p).hom ⁻¹ᵁ U) hdense sat
  have good : range ((v ≫ e) ≫ p).hom ⊆ range U.ι := by
    rw [Category.assoc,U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hsub (mem_range_self x)
  have : LocallyQuasiFinite g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified g.hom
  have dv := Q.dense hconn hn'
  have sec := est R J hp hf hn' hconn hd f b hs pb O T v g ht hv hg het hsm hpr Q
    (Q.irreducible hconn hn') (coarse_positive_dimension v g dv hd) dv
  exact ChartData.of_local_orbit J hn' hconn e hd l tgt src v g Q good J₀ f b hs pb.w
    L orb hol horizontal sec

/-- Selection uses the relative normalization of the smooth open of the
node, and no assumptions on a choice of normalized component. -/
theorem ChartStepAt.of_relative [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    (P : RelativeScalarAtlas D σ J₀)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal) (quo : OpenQuotients)
    (est : FibreEstimates G H J₀ L) : ChartStepAt D σ := by
  intro W a hσ _ hd _ hc U hq hf _ hi _ ha hn he
  obtain ⟨h,_,hb,hs⟩ := he
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have laws := NormAction.laws D U a h hb hs
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a h hb hs) (positive_normalization U hd)
  have laws' := C.laws
  have ht := C.target (NormAction.target D U a h hb hs)
  have hs' := C.source (NormAction.source D U a h hb hs)
  rw [← Category.assoc] at ht hs'
  have hp : C.complex.base = C.atlas.p := C.e.over.symm
  have hnorm : IsFinite (normMap W U).hom := hf
  have hop : IsOpenImmersion C.inc.hom := C.op
  have hcl : IsClosedImmersion C.inc.hom := C.cl
  exact ChartData.of_relative_part C.complex hp C.saturatedConnected hc hσ hn ha C.inc C.pos
    (part_dense U C.inc) _ ht hs'.w.symm P L orb hol horizontal quo est

/-- The representatives may be supplied on the reduction of just the chosen
fibre of the given atlas, including at singular points. -/
theorem ChartStepAt.of_reduced [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    [IsSFT (pullback.fst σ D.p)]
    (P : (RelativeDiagonal.J₀ D σ).reduced.GermPresentation G M)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (quo : OpenQuotients)
    (est : ∀ L, (RelativeDiagonal.J₀ D σ).GermOrbits G L → (∀ x, (L x).BranchHorizontal) →
      FibreEstimates G H (RelativeDiagonal.J₀ D σ) (M := M) L) : ChartStepAt D σ := by
  obtain ⟨L,orb,hh⟩ := (RelativeDiagonal.J₀ D σ).germs_of_reduced_presentation P
  exact ChartStepAt.of_relative (RelativeDiagonal.scalarAtlas D σ) L orb hol hh quo (est L orb hh)

#print axioms ChartData.of_relative_part
#print axioms ChartStepAt.of_relative
#print axioms ChartStepAt.of_reduced
end Positive.Active
end
