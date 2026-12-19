import TestPositive50

/-! # §6. The actual period on the intersection of two good opens

Keep the branch and its differential, changing only the chart on the source.
A cartesian open section is enough: no smoothness of the whole modification,
no global finiteness of its period, and no rank assumption on its boundary.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology Filter Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.Active Positive.PathGeneration Positive.Resolved
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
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
    {X Y Z : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
    {o : π.An s₀ → Set (D.Domain b)} {G : Set (π.An s₀)}

/-- Both directions are pointwise. In the restriction direction the inverse
chart is only used near the specified point, not on the whole target. -/
theorem fullAt_open_iff (j : Y ⟶ X) [IsOpenImmersion j] (w : j ≫ π = ρ) (y : ρ.An s₀) :
    FullAt D b Γ hΓ (o ∘ j.an w) y ↔ FullAt D b Γ hΓ o (j.an w y) := by
  let := D.domainAction b Γ hΓ
  have : Nonempty (ρ.An s₀) := ⟨y⟩
  let e := j.anOpenChart (s := s₀) w
  have hy : y ∈ e.source := mem_univ _
  change FullAt D b Γ hΓ (o ∘ e) y ↔ FullAt D b Γ hΓ o (e y)
  constructor
  · rintro ⟨n,c,hc,F,hF,hk⟩
    refine ⟨n,e.symm.trans c,?_,F,?_,?_⟩
    · rw [RegChart.trans_source]
      exact ⟨e.map_source hy,mem_preimage.mpr (by rwa [e.left_inv hy])⟩
    · rw [RegChart.coe_trans,Function.comp_apply,e.left_inv hy]
      exact hF
    · rw [RegChart.coe_trans,Function.comp_apply,e.left_inv hy]
      exact hk
  · rintro ⟨n,c,hc,F,hF,hk⟩
    refine ⟨n,e.trans c,by rw [RegChart.trans_source]; exact ⟨hy,hc⟩,F,?_,hk⟩
    have ev := e.eventually_right_inv (e.map_source hy)
    have ht := (c.symm_regAt (c.map_source hc)).continuousAt
    rw [← c.left_inv hc] at ev
    filter_upwards [hF,ht.eventually ev] with z hz he
    exact ⟨hz.1,hz.2.1,hz.2.2.trans (congrArg o he.symm)⟩

/-- The open is part of the statement. Nothing is asserted about fibres
meeting its complement. -/
structure RankOpen (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (Γ : Subgroup (W ≃ₗ[ℝ] W))
    (hΓ : Γ ≤ realIsometries D.Q) (o : π.An s₀ → Set (D.Domain b)) (G : Set (π.An s₀)) : Prop where
  op : IsOpen G
  dense : Dense G
  finite : ∀ d, (G ∩ o ⁻¹' {d}).Finite
  rank : Dense (interior {y ∈ G | FullAt D b Γ hΓ o y})

namespace RankOpen

theorem discrete [IsSeparated π] (h : RankOpen D b Γ hΓ o G) (d) :
    _root_.IsDiscrete (G ∩ o ⁻¹' {d}) := (h.finite d).isDiscrete

/-- Restrict an old good open along an arbitrary open immersion. -/
theorem pull (h : RankOpen D b Γ hΓ o G) (j : Y ⟶ X) [IsOpenImmersion j] (w : j ≫ π = ρ) :
    RankOpen D b Γ hΓ (o ∘ j.an w) (j.an w ⁻¹' G) := by
  have e := j.isOpenEmbedding_an (s := s₀) w
  refine ⟨h.op.preimage e.continuous,h.dense.preimage e.isOpenMap,fun d ↦ ?_,?_⟩
  · exact (h.finite d).preimage (f := j.an w) e.injective.injOn
  · apply (h.rank.preimage e.isOpenMap).mono
    apply interior_maximal _ (isOpen_interior.preimage e.continuous)
    intro y hy
    have hm := interior_subset (show j.an w y ∈ _ from hy)
    exact ⟨hm.1,(fullAt_open_iff j w y).mpr hm.2⟩

/-- Extend the *open*, not the assertion at any point outside the image. -/
theorem image [LocallyOfFiniteType π] (j : Y ⟶ X) [IsOpenImmersion j] (w : j ≫ π = ρ)
    (hj : DenseRange j) {H : Set (ρ.An s₀)} (h : RankOpen D b Γ hΓ (o ∘ j.an w) H) :
    RankOpen D b Γ hΓ o (j.an w '' H) := by
  have e := j.isOpenEmbedding_an (s := s₀) w
  have dj : DenseRange (j.an (s := s₀) w) := by
    rw [DenseRange,j.range_an_support]
    exact π.dense_anSupport_open s₀ j.isOpenEmbedding.isOpen_range hj
  refine ⟨e.isOpenMap _ h.op,dj.dense_image e.continuous h.dense,fun d ↦ ?_,?_⟩
  · apply ((h.finite d).image (j.an w)).subset
    rintro _ ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨y,⟨hy,hd⟩,rfl⟩
  · apply (dj.dense_image e.continuous h.rank).mono
    apply interior_maximal _ (e.isOpenMap _ isOpen_interior)
    rintro _ ⟨y,hy,rfl⟩
    have hm := interior_subset hy
    exact ⟨⟨y,hm.1,rfl⟩,(fullAt_open_iff j w y).mp hm.2⟩

section Square
variable {i : Z ⟶ X} {j : Z ⟶ Y} {q : Y ⟶ X}
    (sq : IsPullback j (𝟙 Z) q i) (w : q ≫ π = ρ)

include sq w in
private theorem square_over : j ≫ ρ = i ≫ π := by
  rw [← w,← Category.assoc,sq.w,Category.id_comp]

include sq in
private theorem square_an : q.an (s := s₀) w ∘ j.an (square_over sq w) =
    i.an (π' := π) rfl := by
  funext x
  apply Subtype.ext
  change q.pt (j.pt x.val) = i.pt x.val
  rw [← Scheme.pt.pt_comp,sq.w,Category.id_comp]

variable [IsOpenImmersion i]

include sq in
private theorem square_range : range (j.an (s := s₀) (square_over sq w)) =
    q.an w ⁻¹' locus i π s₀ := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have eq : range j = q ⁻¹' range i := by
    simpa only [preimage_univ,image_univ] using Scheme.image_preimage_eq_of_isPullback sq.flip univ
  rw [j.range_an_support,eq]
  rfl

include sq in
/-- Equality of the two rank predicates on the entire isomorphism open. -/
theorem fullAt_iff {x : ρ.An s₀} (hx : q.an w x ∈ locus i π s₀) :
    FullAt D b Γ hΓ (o ∘ q.an w) x ↔ FullAt D b Γ hΓ o (q.an w x) := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hx' : x ∈ range (j.an (square_over sq w)) := by rw [square_range sq w]; exact hx
  obtain ⟨z,rfl⟩ := hx'
  rw [← fullAt_open_iff j (square_over sq w) z,Function.comp_assoc,square_an sq w]
  rw [fullAt_open_iff i rfl z]
  exact iff_of_eq (congrArg (FullAt D b Γ hΓ o) (congrFun (square_an sq w) z).symm)

include sq in
/-- Pull back through a possibly singular modification. The new open is
precisely the inverse image of the intersection, not a chosen subopen. -/
theorem on_iso [LocallyOfFiniteType ρ] (hj : DenseRange j) (h : RankOpen D b Γ hΓ o G) :
    RankOpen D b Γ hΓ (o ∘ q.an w) (q.an w ⁻¹' (G ∩ locus i π s₀)) := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have a := h.pull i rfl
  rw [← square_an sq w,← Function.comp_assoc] at a
  have k := image j (square_over sq w) hj a
  rw [preimage_comp,image_preimage_eq_inter_range,square_range sq w] at k
  exact k

include sq in
/-- Descend from an old model on its own isomorphism open to the node. -/
theorem down [LocallyOfFiniteType π] (hi : DenseRange i)
    (h : RankOpen D b Γ hΓ (o ∘ q.an w) (q.an w ⁻¹' locus i π s₀)) :
    RankOpen D b Γ hΓ o (locus i π s₀) := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have a := h.pull j (square_over sq w)
  rw [Function.comp_assoc,square_an sq w,← square_range sq w,preimage_range] at a
  have k := image i rfl hi a
  rw [image_univ,i.range_an_support] at k
  exact k
end Square

/-- Specialization to a new resolution, even one whose given open differs
from the old one. Its own dense section suffices. -/
theorem on_resolution {u : Z ⟶ Sp ℂ} {M : Resolution.Model u} {q : M.Y ⟶ X}
    {i : Z ⟶ X} [IsOpenImmersion i] (hq : M.Resolves i π q) (h : RankOpen D b Γ hΓ o G) :
    RankOpen D b Γ hΓ (o ∘ q.an hq.over) (q.an hq.over ⁻¹' (G ∩ locus i π s₀)) := by
  have := IsQuasiProjective.locallyOfFiniteType M.π
  exact on_iso hq.isPullback hq.over M.dense h

end RankOpen

namespace RankOpen
#print axioms square_over
#print axioms square_an
#print axioms square_range
end RankOpen
#print axioms fullAt_open_iff
#print axioms RankOpen.discrete
#print axioms RankOpen.pull
#print axioms RankOpen.image
#print axioms RankOpen.fullAt_iff
#print axioms RankOpen.on_iso
#print axioms RankOpen.down
#print axioms RankOpen.on_resolution
end Positive.TheoremSix.Isolated.Strict49
