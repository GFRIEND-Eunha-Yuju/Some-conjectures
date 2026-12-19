import TestPositive50OpenApply

/-! # §6. Simultaneous rank on the actual positive comparison

The open on the common model is the same via either projection. Its full
points map to full points on both sides, for the very same period. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Set OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.PathGeneration Positive.Resolved Positive.Whole
open Q478.Res Q478.Res.Glue FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Positive.TheoremSix.Isolated.Strict49
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {period : J.obj.ratPt → Set (D.Domain b)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {hr : L.Resolves i J.reduced.obj.π r}

/-- The equations of functions and opens hold on the whole source. Only
rank comparisons are restricted to the good open. -/
def JointRank (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (Γ : Subgroup (W ≃ₗ[ℝ] W))
    (hΓ : Γ ≤ realIsometries D.Q) (period : J.obj.ratPt → Set (D.Domain b))
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {f : I.obj ⟶ J.obj} (A : Part I J f hp)
    (E : Refinement I (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) (pullback.snd p A.g.hom))
    {j : A.U.toScheme ⟶ E.K.blowup} {M : Resolution.Model (A.U.ι ≫ I.obj.π)}
    {a : M.Y ⟶ A.N.Y} {v : M.Y ⟶ E.K.blowup}
    (c : Common A.U.ι I.obj.π A.q E.K.π A.N.j j M a v) : Prop :=
  let U := locus A.U.ι I.obj.π s₀
  let k := E.K.π.an (π' := I.obj.π) (s := s₀) rfl
  let g := (a ≫ A.q).an (s := s₀) c.base.over
  let t := v.an (s := s₀) c.right.over
  let o := period ∘ f.pt
  let H := g ⁻¹' U
  let m := o ∘ g
  ∃ wa : a ≫ A.N.π = M.π,
    let s := a.an (s := s₀) wa
    g = A.q.an A.resolves.over ∘ s ∧ g = k ∘ t ∧
    H = s ⁻¹' A.W ∧ H = t ⁻¹' (k ⁻¹' U) ∧
    RankOpen D b Γ hΓ (period ∘ A.toAtlas) A.W ∧ RankOpen D b Γ hΓ o U ∧
    RankOpen D b Γ hΓ (o ∘ k) (k ⁻¹' U) ∧ RankOpen D b Γ hΓ m H ∧
    (∀ d, _root_.IsDiscrete (k ⁻¹' U ∩ (o ∘ k) ⁻¹' {d}) ∧
      _root_.IsDiscrete (H ∩ m ⁻¹' {d})) ∧
    (∀ y ∈ H, (FullAt D b Γ hΓ m y ↔ FullAt D b Γ hΓ (period ∘ A.toAtlas) (s y)) ∧
      (FullAt D b Γ hΓ m y ↔ FullAt D b Γ hΓ (o ∘ k) (t y))) ∧
    (Nonempty I.obj.X → ∃ y ∈ H, FullAt D b Γ hΓ m y ∧
      FullAt D b Γ hΓ (period ∘ A.toAtlas) (s y) ∧ FullAt D b Γ hΓ (o ∘ k) (t y))

/-- No surjectivity of the old map to the raw pullback is used. -/
theorem joint_rank (C : Comparison J hr) {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    (A : Part I J f C.hp) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (E : Refinement I (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) (pullback.snd C.p A.g.hom))
    {j : A.U.toScheme ⟶ E.K.blowup} {M : Resolution.Model (A.U.ι ≫ I.obj.π)}
    {a : M.Y ⟶ A.N.Y} {v : M.Y ⟶ E.K.blowup}
    (c : Common A.U.ι I.obj.π A.q E.K.π A.N.j j M a v) :
    JointRank D b Γ hΓ period A E c := by
  unfold JointRank
  intro U k g t o H m
  have wa : a ≫ A.N.π = M.π := by rw [← A.resolves.over]; exact c.left.over
  refine ⟨wa,?_⟩
  intro s
  have left : g = A.q.an A.resolves.over ∘ s := a.an_comp wa _ A.resolves.over
  have right : g = k ∘ t := by
    funext y
    apply Subtype.ext
    change (a ≫ A.q).pt y.val = E.K.π.pt (v.pt y.val)
    rw [c.comm,Scheme.pt.pt_comp]
  have l : H = s ⁻¹' A.W := by unfold H; rw [left]; rfl
  have u : H = t ⁻¹' (k ⁻¹' U) := by unfold H; rw [right]; rfl
  obtain ⟨old,base⟩ := rank_of_part C A hf hl
  obtain ⟨strict,sd,sr⟩ := part_on_refinement C A hf hl E
  have common := part_on_resolution C A hf hl c.base
  dsimp only at common
  rw [inter_self] at common
  obtain ⟨model,md,mr⟩ := common
  have both (y) (hy : y ∈ H) :
      (FullAt D b Γ hΓ m y ↔ FullAt D b Γ hΓ (period ∘ A.toAtlas) (s y)) ∧
      (FullAt D b Γ hΓ m y ↔ FullAt D b Γ hΓ (o ∘ k) (t y)) := by
    have lhs := RankOpen.fullAt_iff (o := o) (hΓ := hΓ) A.resolves.isPullback A.resolves.over
      (x := s y) (show y ∈ s ⁻¹' A.W by rwa [← l])
    have rhs := sr (t y) (show y ∈ t ⁻¹' (k ⁻¹' U) by rwa [← u])
    have e : FullAt D b Γ hΓ m y ↔ FullAt D b Γ hΓ o (g y) := mr y hy
    constructor
    · refine e.trans ?_
      rw [left]
      exact lhs.symm
    · refine e.trans ?_
      rw [right]
      exact rhs.symm
  refine ⟨left,right,l,u,old,base,strict,model,fun d ↦ ⟨sd d,md d⟩,both,?_⟩
  intro ne
  have := c.onto_base
  have : Nonempty M.Y := (a ≫ A.q).surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType M.π
  have : Nonempty (M.π.An s₀) := (M.π.denseRange_anSupport _).nonempty
  obtain ⟨y,hy⟩ := model.rank.nonempty
  obtain ⟨hm,full⟩ := interior_subset hy
  exact ⟨y,hm,full,(both y hm).1.mp full,(both y hm).2.mp full⟩

/-- The comparison is fixed before all nodes. No `Part`, split, common
model, rank open or rank hypothesis needs to be supplied by the caller. -/
theorem positive_rank_nodes [IsAffine R.U] [IsOpenImmersion i]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B) [GroupoidLaws B]
      [AlgebraicGeometry.IsReduced I.obj.X], I.base = B.p →
      ∀ (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R),
      l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ (S : Split I) (A : Part S.complex J (S.inc ≫ f) C.hp) (_ : A.Arrows)
        (E : Refinement S.complex (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus)
          (pullback.snd C.p A.g.hom))
        (j : A.U.toScheme ⟶ E.K.blowup) (M : Resolution.Model (A.U.ι ≫ S.complex.obj.π))
        (a : M.Y ⟶ A.N.Y) (v : M.Y ⟶ E.K.blowup)
        (c : Common A.U.ι S.complex.obj.π A.q E.K.π A.N.j j M a v),
        (0 < topologicalKrullDim B.U → Nonempty S.complex.obj.X) ∧
        S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧ E.D.Saturated (E.K.π ⁻¹ᵁ A.U) ∧
        a ≫ pullback.lift A.b A.q A.comm = v ≫ E.r ∧
        range (pullback.lift A.b A.q A.comm) = range E.r ∧ JointRank D b Γ hΓ period A E c := by
  obtain ⟨C,nodes⟩ := positive_nodes hr hi dim
  refine ⟨C,?_⟩
  intro B I _ _ hb f _ l hu hv
  obtain ⟨S,A,F,E,j,M,a,v,sat,up,c,eq,im⟩ := nodes I hb f l hu hv
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  exact ⟨S,A,F,E,j,M,a,v,c,S.nonempty,sat,up,eq,im,joint_rank C A hf hl E c⟩

#print axioms JointRank
#print axioms joint_rank
#print axioms positive_rank_nodes
end Positive.TheoremSix.Isolated.Strict49
