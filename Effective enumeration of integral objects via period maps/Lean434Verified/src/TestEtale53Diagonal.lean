import TestEtale53Reduced

/-! # Universal Zariski openness of the finite branch and its diagonal

The surjective closed immersion into the pullback is enough: universal
openness descends under proper surjections, also for the diagonal. This
retains arbitrary changes of base, including nonreduced ones. Openness of
the diagonal here means universally open, not an open immersion.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 450000
namespace Positive.TheoremSix.Etale53
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {A B X Y I : Scheme.{0}}

private theorem source_surj (m : A ⟶ B) [Surjective m] (l : B ⟶ Y)
    (op : UniversallyOpen (m ≫ l)) : UniversallyOpen l := by
  refine ⟨universally_mk' _ _ fun {T} f _ ↦ ?_⟩
  let a := pullback.map f (m ≫ l) f l (𝟙 _) m (𝟙 _) (by simp) (by simp)
  have sur : Surjective a := MorphismProperty.pullbackMap (P := @Surjective)
    (inferInstance : Surjective (𝟙 T)) (inferInstance : Surjective m) (Category.id_comp f).symm rfl
  apply IsOpenMap.of_comp a.continuous a.surjective
  have eq : a ≫ pullback.fst f l = pullback.fst f (m ≫ l) := by simp [a]
  exact (show IsOpenMap (a ≫ pullback.fst f l) by rw [eq]; exact Scheme.Hom.isOpenMap _)

private theorem thickening_open (m : A ⟶ B) [IsClosedImmersion m] [Surjective m] :
    UniversallyOpen m := by
  refine ⟨universally_mk' _ _ fun {T} f _ ↦ ?_⟩
  let a := pullback.fst f m
  have ho : Topology.IsOpenEmbedding a :=
    ⟨a.isClosedEmbedding.isEmbedding,by rw [a.surjective.range_eq]; exact isOpen_univ⟩
  exact ho.isOpenMap

private theorem proper_descent : DescendsAlong (@UniversallyOpen : MorphismProperty Scheme.{0})
    (@Surjective ⊓ @IsProper) := by
  apply DescendsAlong.mk'
  intro Y B X p r _ hp op
  obtain ⟨sur,pr⟩ := hp
  refine ⟨universally_mk' _ _ fun {T} f _ S hS ↦ ?_⟩
  let l := pullback.fst (pullback.fst p f) (pullback.fst p r)
  let a := pullback.map _ _ _ _ (pullback.snd p f) (pullback.snd p r) p
    (pullback.condition ..) (pullback.condition ..)
  have H : IsOpen ((pullback.snd p f).base ⁻¹' ((pullback.fst f r).base '' S)) := by
    rw [← Scheme.image_preimage_eq_of_isPullback (isPullback_map_snd_snd ..)]
    exact l.isOpenMap _ (hS.preimage a.continuous)
  exact ((pullback.snd p f).isClosedMap.isQuotientMap (pullback.snd p f).continuous
    (pullback.snd p f).surjective).isOpen_preimage.mp H

/-- No flatness assumptions on the proper surjection or on the finite part. -/
private theorem transfer (p : Y ⟶ X) [IsProper p] [Surjective p] (r : B ⟶ X)
    (m : A ⟶ pullback p r) [IsClosedImmersion m] [Surjective m]
    (et : Etale (m ≫ pullback.fst p r)) :
    UniversallyOpen r ∧ UniversallyOpen (pullback.diagonal r) := by
  let l := pullback.fst p r
  have ol : UniversallyOpen l := source_surj m l inferInstance
  have od : UniversallyOpen (pullback.diagonal l) := by
    apply source_surj m
    rw [pullback.comp_diagonal]
    let a := pullback.map (m ≫ l) (m ≫ l) l l m m (𝟙 Y) (by simp) (by simp)
    have om := thickening_open m
    have oa : UniversallyOpen a := MorphismProperty.pullbackMap (P := @UniversallyOpen) om om rfl rfl
    exact MorphismProperty.comp_mem (@UniversallyOpen) _ _
      (inferInstance : UniversallyOpen (pullback.diagonal (m ≫ l))) oa
  have := proper_descent
  have hp : (@Surjective ⊓ @IsProper : MorphismProperty Scheme.{0}) p :=
    ⟨inferInstance,inferInstance⟩
  refine ⟨of_pullback_fst_of_descendsAlong (P := @UniversallyOpen) hp ol,?_⟩
  exact of_pullback_fst_of_descendsAlong (P := MorphismProperty.diagonal (@UniversallyOpen))
    (g := r) hp od

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}

/-- The normalization is universally open with universally open and closed
relative diagonal. In particular distinct geometric sheets cannot merge in
any base change. This does not assert that the diagonal is reduced locally. -/
theorem normalization_open (hp : P.Resolves i π p) (hd : DenseRange i)
    (cmp : ExceptionalComparison i hp.over s₀) (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let r := (e ≫ p).fromNormalization
    UniversallyOpen r ∧ UniversallyOpen (pullback.diagonal r) := by
  have := hp.projective
  have := IsProjective.isProper p
  have : Surjective p := by
    have sub : range i ⊆ range p := by
      rw [← hp.comm]
      rintro _ ⟨x,rfl⟩
      exact ⟨P.j x,rfl⟩
    exact ⟨fun x ↦ closure_minimal sub p.isClosedMap.isClosed_range (hd x)⟩
  let g := e ≫ p
  obtain ⟨cl,sur⟩ := normalization_immersion hp hd cmp e
  apply transfer p g.fromNormalization
    (pullback.lift e g.toNormalization g.toNormalization_fromNormalization.symm)
  rw [pullback.lift_fst]; infer_instance

#print axioms normalization_open
end Positive.TheoremSix.Etale53
