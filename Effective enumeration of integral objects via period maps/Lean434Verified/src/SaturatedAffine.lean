import AffineFiniteShrink
import PathAction

/-! # Principal saturated windows for affine étale atlases -/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
namespace Positive.Active.SaturatedAffine
open FiniteShrink
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {X Y S : Scheme.{u}}

/-- Even if the source map is finite only above `D(f)`, the locus in `D(f)`
where the other endpoint of every arrow belongs to `D(f)` is a single
principal open of the ambient affine scheme. -/
theorem exists_basicOpen_all_fiber [IsAffine Y] (s t : X ⟶ Y) [Etale s]
    (f : Γ(Y, ⊤)) (hs : IsFinite (s ∣_ Y.basicOpen f)) :
    ∃ b : Γ(Y, ⊤), ∀ y : Y, y ∈ Y.basicOpen b ↔
      y ∈ Y.basicOpen f ∧ ∀ x : X, s x = y → t x ∈ Y.basicOpen f := by
  let W := Y.basicOpen f
  let R := s ⁻¹ᵁ W
  let g := R.ι ≫ t
  have : IsAffine W.toScheme := (isAffineOpen_top Y).basicOpen f
  obtain ⟨d, hd⟩ := exists_fiber_basicOpen (s ∣_ W) (g.app ⊤ f)
  rw [← Scheme.preimage_basicOpen] at hd
  obtain ⟨b, hb⟩ := (isAffineOpen_top Y).basicOpen_basicOpen_is_basicOpen f (W.topIso.hom d)
  have he : Y.basicOpen b = W.ι ''ᵁ W.toScheme.basicOpen d := by
    rw [hb, ← W.ι_image_basicOpen_topIso_inv]
    rw [← ConcreteCategory.comp_apply, W.topIso.hom_inv_id]
    rfl
  have heq (z : R) : W.ι ((s ∣_ W) z) = s z.val := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  refine ⟨b, fun y ↦ ?_⟩
  rw [he]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.property, fun x hx ↦ ?_⟩
    let z : R := ⟨x, show s x ∈ W from hx.symm ▸ w.property⟩
    exact (hd w).mp hw z (W.ι.isOpenEmbedding.injective ((heq z).trans hx))
  · rintro ⟨hy,h⟩
    refine ⟨⟨y,hy⟩, (hd _).mpr ?_, rfl⟩
    intro z hz
    apply h z.val
    rw [← heq, hz, Scheme.Opens.ι_apply]

variable (A : Atlas S)

/-- Under finiteness over a principal open, the largest saturated open
inside it is principal. Its complement is precisely the orbit of the bad
locus, without taking a closure. -/
theorem core_basicOpen [IsAffine A.U] (f : Γ(A.U, ⊤)) (hs : IsFinite (A.s ∣_ A.U.basicOpen f)) :
    ∃ b : Γ(A.U, ⊤), A.U.basicOpen b = FiniteShrink.core A (A.U.basicOpen f) ∧
      (A.U.basicOpen b : Set A.U) = (orbit A (A.U.basicOpen f : Set A.U)ᶜ)ᶜ := by
  let W := A.U.basicOpen f
  obtain ⟨b,hb⟩ := exists_basicOpen_all_fiber A.s A.t f hs
  have hi (r : A.R) : A.s (A.inv r) = A.t r ∧ A.t (A.inv r) = A.s r := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply A.inv A.t, A.inv_s, A.inv_t]
    exact ⟨rfl, rfl⟩
  have he : (A.U.basicOpen b : Set A.U) = (orbit A (W : Set A.U)ᶜ)ᶜ := by
    ext y
    rw [SetLike.mem_coe, hb]
    constructor
    · rintro ⟨_,h⟩ ⟨r,hr,rfl⟩
      exact hr ((hi r).2 ▸ h (A.inv r) (hi r).1)
    · intro h
      refine ⟨Classical.byContradiction (fun hy ↦ h (subset_orbit A (W : Set A.U)ᶜ hy)), ?_⟩
      intro r hr
      by_contra ht
      exact h ⟨A.inv r, show A.s (A.inv r) ∉ W by rw [(hi r).1]; exact ht, (hi r).2.trans hr⟩
  refine ⟨b, ?_, he⟩
  have hc : IsClosed (orbit A (W : Set A.U)ᶜ) := isOpen_compl_iff.mp (he ▸ (A.U.basicOpen b).isOpen)
  apply SetLike.coe_injective
  change _ = (closure (orbit A (W : Set A.U)ᶜ))ᶜ
  rwa [hc.closure_eq]

/-- Every finite saturated set in the finite locus admits arbitrarily small
saturated principal neighbourhoods. The prescribed open can be unsaturated. -/
theorem exists_basicOpen_of_saturated [IsAffine A.U] {W : A.U.Opens}
    (hs : IsFinite (A.s ∣_ W)) {F : Set A.U} (hF : F.Finite) (hsat : A.s ⁻¹' F = A.t ⁻¹' F)
    (hFW : F ⊆ (W : Set A.U)) :
    ∃ b : Γ(A.U, ⊤), A.U.basicOpen b ≤ W ∧ F ⊆ (A.U.basicOpen b : Set A.U) ∧
      A.s ⁻¹ᵁ A.U.basicOpen b = A.t ⁻¹ᵁ A.U.basicOpen b ∧ IsFinite (A.s ∣_ A.U.basicOpen b) := by
  obtain ⟨f,hf,hFf⟩ := exists_basicOpen_of_finite hF hFW
  obtain ⟨b,hb,he⟩ := core_basicOpen A f (finite_restrict_of_le hs hf)
  have hle := hb.le.trans ((core_le A _).trans hf)
  refine ⟨b,hle,?_,by rw [hb]; exact FiniteShrink.core_saturated A _,finite_restrict_of_le hs hle⟩
  rw [he]
  rintro _ hx ⟨r,hr,rfl⟩
  have ht : r ∈ A.t ⁻¹' F := hx
  rw [← hsat] at ht
  exact hr (hFf ht)

/-- Invariance of the full set of generic points, even for a reducible atlas. -/
theorem genericPoints_saturated : A.s ⁻¹' genericPoints A.U = A.t ⁻¹' genericPoints A.U := by
  ext r
  rw [mem_preimage, mem_preimage, ← Scheme.isMax_iff_generic, ← Scheme.isMax_iff_generic]
  refine ⟨fun hr ↦ ?_,fun hr ↦ generic_source A hr⟩
  have h : IsMax (A.t (A.inv r)) := by rw [← Scheme.Hom.comp_apply, A.inv_t]; exact hr
  have h' := generic_source A h
  rw [← Scheme.Hom.comp_apply, A.inv_s] at h'
  exact h'

/-- Retain all generic points when passing to a saturated principal open.
Only the number of irreducible components needs to be finite. -/
theorem exists_dense_basicOpen_le [IsAffine A.U] [QuasiSeparatedSpace S]
    (hfin : (irreducibleComponents A.U).Finite) (W : A.U.Opens)
    (hW : ∀ x : A.U, IsMax x → x ∈ W) :
    ∃ b : Γ(A.U, ⊤), A.U.basicOpen b ≤ W ∧ Dense (A.U.basicOpen b : Set A.U) ∧
      A.s ⁻¹ᵁ A.U.basicOpen b = A.t ⁻¹ᵁ A.U.basicOpen b ∧
      IsFinite (A.s ∣_ A.U.basicOpen b) ∧ IsFinite (A.t ∣_ A.U.basicOpen b) := by
  have : IsSeparated A.s := by rw [← pullback.lift_fst A.s A.t A.over]; infer_instance
  have : IsSeparated A.t := by rw [← pullback.lift_snd A.s A.t A.over]; infer_instance
  have : QuasiCompact A.s := by rw [← pullback.lift_fst A.s A.t A.over]; infer_instance
  have : QuasiCompact A.t := by rw [← pullback.lift_snd A.s A.t A.over]; infer_instance
  obtain ⟨V,hle,hg,_,_,hs,ht⟩ := exists_dense_saturated_finite_le A W hW
  obtain ⟨b,hb,hgb,hsat,hfs⟩ := exists_basicOpen_of_saturated A hs (genericPoints.finite hfin)
    (genericPoints_saturated A) (fun x hx ↦ hg x (Scheme.isMax_iff_generic.mpr hx))
  exact ⟨b,hb.trans hle,(dense_iff_closure_eq.mpr genericPoints.closure).mono hgb,hsat,hfs,
    finite_restrict_of_le ht hb⟩

/-- An affine complex atlas admits a dense saturated principal open inside
any given dense open, with both endpoints finite. No normality or groupoid
laws are needed. -/
theorem exists_complex_le {B : Atlas (Sp ℂ)} (J : ComplexAtlas B) [IsAffine B.U]
    [Nonempty B.U] (W : B.U.Opens) (hd : Dense (W : Set B.U)) :
    ∃ V : B.U.Opens, (V : Set B.U).Nonempty ∧ IsAffineOpen V ∧
      B.s ⁻¹ᵁ V = B.t ⁻¹ᵁ V ∧ IsFinite (B.s ∣_ V) ∧ IsFinite (B.t ∣_ V) ∧
      V ≤ W ∧ Dense (V : Set B.U) ∧ ∃ b : Γ(B.U, ⊤), V = B.U.basicOpen b := by
  have : IsSFT J.base := J.objFT
  have : IsLocallyNoetherian B.U := LocallyOfFiniteType.isLocallyNoetherian J.base
  have : AlgebraicGeometry.IsNoetherian B.U := by constructor
  have hW (x : B.U) (hx : IsMax x) : x ∈ W := by
    obtain ⟨y,hy,hxy⟩ := (Scheme.mem_closure_open_iff W.isOpen).mp (hd x)
    exact (show x ⤳ y from hx hxy).mem_open W.isOpen hy
  obtain ⟨b,hb,hdb,hsat,hs,ht⟩ := exists_dense_basicOpen_le B
    NoetherianSpace.finite_irreducibleComponents W hW
  exact ⟨_,hdb.nonempty,(isAffineOpen_top B.U).basicOpen b,hsat,hs,ht,hb,hdb,b,rfl⟩

#print axioms core_basicOpen
#print axioms exists_dense_basicOpen_le
#print axioms exists_complex_le
end Positive.Active.SaturatedAffine
end
