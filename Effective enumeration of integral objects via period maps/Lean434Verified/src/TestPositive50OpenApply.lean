import TestPositive50Open

/-! # §6. Rank on the strict model and on new resolutions of a positive node

Use `Part.fibres` and `Comparison.part_rank` on the same old model. Descend
over its actual good locus and intersect with the new isomorphism locus.
Neither the new rank nor any fibre bound on a composite is an input.
-/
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

/-- No smoothness of the strict blowup. Its section on `O` is dense by
`E.dense`, and cartesian by `E.iso`. -/
theorem RankOpen.on_refinement {Y : Scheme.{0}} {O : B.U.Opens} {p : Y ⟶ B.U}
    (E : Refinement I O p) {o : I.obj.ratPt → Set (D.Domain b)} {G : Set I.obj.ratPt}
    (h : RankOpen D b Γ hΓ o G) :
    let k := E.K.π.an (π' := I.obj.π) (s := s₀) rfl
    RankOpen D b Γ hΓ (o ∘ k) (k ⁻¹' (G ∩ locus O.ι I.obj.π s₀)) := by
  have : IsSFT I.obj.π := I.objFT
  have := E.proj
  have := IsProjective.isProper E.K.π
  have := E.iso
  have dj : DenseRange (sectionOver E.K.π O) := by
    rw [DenseRange,IsolatedCentre.range_section]; exact E.dense
  exact RankOpen.on_iso (sectionOver_cartesian E.K.π O) rfl dj h

/-- The actual input of the transfer, from the original period. In particular
no countability of the group or compatibility of extra chosen lifts is used. -/
theorem rank_of_part (C : Comparison J hr) {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    (A : Part I J f C.hp) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    RankOpen D b Γ hΓ (period ∘ A.toAtlas) A.W ∧
    RankOpen D b Γ hΓ (period ∘ f.pt) (locus A.U.ι I.obj.π s₀) := by
  obtain ⟨op,den,fin⟩ := A.fibres hf
  have old : RankOpen D b Γ hΓ (period ∘ A.toAtlas) A.W :=
    ⟨op,den,fun d ↦ (fin d).1,C.part_rank A hf hl⟩
  have : IsSFT I.obj.π := I.objFT
  exact ⟨old,RankOpen.down A.resolves.isPullback A.resolves.over A.dense old⟩

/-- An arbitrary further smooth model, in particular a `SmoothModel.base`
from an independent construction. Its open need not equal or contain `A.U`. -/
theorem part_on_resolution (C : Comparison J hr) {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    (A : Part I J f C.hp) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {X : Scheme.{0}} {t : X ⟶ I.obj.X} [IsOpenImmersion t]
    {u : X ⟶ Sp ℂ} {M : Resolution.Model u} {q : M.Y ⟶ I.obj.X}
    (hq : M.Resolves t I.obj.π q) :
    let g := q.an (s := s₀) hq.over
    let U := g ⁻¹' (locus A.U.ι I.obj.π s₀ ∩ locus t I.obj.π s₀)
    let o := (period ∘ f.pt) ∘ g
    RankOpen D b Γ hΓ o U ∧ (∀ d, _root_.IsDiscrete (U ∩ o ⁻¹' {d})) ∧
      ∀ y ∈ U, FullAt D b Γ hΓ o y ↔ FullAt D b Γ hΓ (period ∘ f.pt) (g y) := by
  have := IsQuasiProjective.isSeparated M.π
  have h := (rank_of_part C A hf hl).2.on_resolution hq
  exact ⟨h,h.discrete,fun _ hy ↦ RankOpen.fullAt_iff hq.isPullback hq.over hy.2⟩

/-- On the strict comparison the intersection is *exactly* the old open:
`A.good` implies inclusion in the larger open on which `E` is an isomorphism. -/
theorem part_on_refinement (C : Comparison J hr) {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    (A : Part I J f C.hp) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (E : Refinement I (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) (pullback.snd C.p A.g.hom)) :
    let k := E.K.π.an (π' := I.obj.π) (s := s₀) rfl
    let U := k ⁻¹' locus A.U.ι I.obj.π s₀
    let o := (period ∘ f.pt) ∘ k
    RankOpen D b Γ hΓ o U ∧ (∀ d, _root_.IsDiscrete (U ∩ o ⁻¹' {d})) ∧
      ∀ y ∈ U, FullAt D b Γ hΓ o y ↔ FullAt D b Γ hΓ (period ∘ f.pt) (k y) := by
  let O := A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  have sub : locus A.U.ι I.obj.π s₀ ⊆ locus O.ι I.obj.π s₀ := by
    unfold Glue.locus
    rw [A.U.range_ι,O.range_ι,A.good]
    exact preimage_mono (fun _ hx ↦ hx.2)
  have h := (rank_of_part C A hf hl).2.on_refinement E
  dsimp only at h
  rw [inter_eq_self_of_subset_left sub] at h
  have : IsSFT I.obj.π := I.objFT
  have := E.proj
  have := IsProjective.isProper E.K.π
  have := E.iso
  exact ⟨h,h.discrete,fun _ hy ↦
    RankOpen.fullAt_iff (sectionOver_cartesian E.K.π O) rfl (sub hy)⟩

#print axioms RankOpen.on_refinement
#print axioms rank_of_part
#print axioms part_on_resolution
#print axioms part_on_refinement
end Positive.TheoremSix.Isolated.Strict49
