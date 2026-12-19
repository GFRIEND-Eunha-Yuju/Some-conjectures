import ComponentWindow
import AtlasDiagonal

/-! # Construct the coarse window using only one clopen part

The coarse scheme and quotient conditions concern the chosen part, which
may be a proper subset of the normalization. The component map is required
to be Cartesian on targets, as for a saturated union of components.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {N W O Z : SchFT ℂ}
    {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}

/-- On the good dense open of the component, the étale window, dimension,
comparison map, backwards action and point fibres follow from the quotient. -/
theorem component_coarse (J : ComplexAtlas R)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hpos : 0 < topologicalKrullDim R.U)
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (c : J.obj ⟶ Z) (j : O ⟶ Z) [IsOpenImmersion j.hom] [IsDominant j.hom]
    (V : R.U.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c.hom)]
    (good : Set.range (V.ι ≫ (e ≫ p).hom) ⊆ Set.range U.ι)
    (hcov : Set.range j.hom ⊆ Set.range c.hom)
    (hbad : Disjoint (Set.range j.hom) (c.hom '' (V : Set R.U)ᶜ))
    (hover : R.s ≫ c.hom = R.t ≫ c.hom)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ V → x ≫ c.hom = y ≫ c.hom →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y) :
    0 < topologicalKrullDim O.X ∧ ∃ (T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      IsPullback v.hom g.hom c.hom j.hom ∧ IsOpenImmersion (v ≫ e).hom ∧
      Surjective g.hom ∧ Etale g.hom ∧ DenseRange v.hom ∧
      Set.range ((v ≫ e) ≫ p).hom ⊆ Set.range U.ι ∧
      HasAction D (((v ≫ e) ≫ p).hom ≫ a) g.hom ∧
      ∃ B : Window J.source J.target T.ratPt O.ratPt,
        B.obj = v.pt ∧ B.base = g.pt ∧ IsOpenMap B.obj ∧ B.RespectsArrows := by
  obtain ⟨T,v,g,pb⟩ := coarse_pullback c j
  have hv : IsOpenImmersion v.hom := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) pb.flip inferInstance
  have hg := coarse_surjective_of_cartesian pb hcov
  have het := coarse_etale_of_cartesian pb V hbad
  have : LocallyQuasiFinite g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified g.hom
  have hd := coarse_dense_of_cartesian pb V (V.ι ≫ c.hom).isOpenMap
  have hr := coarse_range_of_avoid V pb.w hbad
  have hr' : Set.range v.hom ⊆ (V : Set R.U) := by rwa [V.range_ι] at hr
  obtain ⟨act,win⟩ := J.window_of_coarse v g c.hom j.hom pb hover
    (coarse_range_of_geometric v.hom c.hom hover
      (fun L _ _ x y hx => geo L x y (hr' hx)))
  refine ⟨coarse_positive_dimension v g hd hpos,T,v,g,pb,?_,hg,het,hd,?_,?_,win⟩
  · change IsOpenImmersion (v.hom ≫ e.hom)
    infer_instance
  · rw [Category.assoc]
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hr (Set.mem_range_self x)
    exact good ⟨y,congrArg (e ≫ p).hom hy⟩
  · rw [Category.assoc]
    change HasAction D ((v.hom ≫ (e ≫ p).hom) ≫ a) g.hom
    rw [Category.assoc]
    exact hasAction_of_cartesian_targets _ l tgt src act

#print axioms component_coarse
end Positive.Active
end
