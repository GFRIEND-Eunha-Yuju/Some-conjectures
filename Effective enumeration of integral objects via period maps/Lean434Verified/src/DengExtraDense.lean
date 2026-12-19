import DengExtraBoundary

/-! # Injectivity of restriction past extra boundary components

The complement of E is dense even in the intermediate subspace off D.
Equality there determines continuous representatives locally, without any
frame, growth estimate or value at the centre. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

/-- Density in `U` passes to the intermediate complement by the subspace topology. -/
theorem OffOn.denseRange_forget (i : D ⊆ E) (hd : DenseRange (OffOn.base : OffOn E U → U)) :
    DenseRange (OffOn.forget i : OffOn E U → OffOn D U) := by
  have hb : IsInducing (OffOn.base : OffOn D U → U) := by
    apply (IsInducing.subtypeVal (t := U)).of_comp_iff.mp
    change IsInducing ((Subtype.val : Off D → Y.ratPt) ∘ (Subtype.val : OffOn D U → Off D))
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [DenseRange, hb.dense_iff, ← Set.range_comp]
  exact fun p ↦ hd (OffOn.base p)

/-- Only continuity at the punctured points near `y` is required. -/
theorem eventuallyEq_of_forget {T : Type*} [TopologicalSpace T] [T2Space T]
    {s t : OffOn D U → T} (i : D ⊆ E) (hd : DenseRange (OffOn.base : OffOn E U → U))
    (hs : ∀ᶠ p in punctOn D y U, ContinuousAt s p)
    (ht : ∀ᶠ p in punctOn D y U, ContinuousAt t p)
    (he : s ∘ OffOn.forget i =ᶠ[punctOn E y U] t ∘ OffOn.forget i) :
    s =ᶠ[punctOn D y U] t := by
  rw [EventuallyEq, punctOn, punct, comap_comap, away, eventually_comap,
    eventually_nhdsWithin_iff] at he
  have h := (punct_nhds D y).comp (punctOn_val D y U)
  filter_upwards [hs, ht, h.eventually he.eventually_nhds] with p hsp htp hp
  apply tendsto_nhds_unique_of_frequently_eq hsp.tendsto htp.tendsto
  have hf := mem_closure_iff_frequently.mp (OffOn.denseRange_forget i hd p)
  refine (hf.and_eventually ((hol_val_val p).continuousAt.tendsto.eventually hp)).mono ?_
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  exact hq q.val.property q rfl

variable {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}

/-- Restriction to the full SNC complement is injective for arbitrary zero-weight germs. -/
theorem weightExtra_injective (i : D ⊆ E) (hE : SNC Y.π E) (hc : (boundaryIdeal D).IsCartier)
    (hU : IsOpen U) : Function.Injective (weightExtra m y i hE.isClosed hc) := by
  rintro ⟨_, s, hs, rfl⟩ ⟨_, t, ht, rfl⟩ he
  have he' : (↑(s ∘ OffOn.forget i) : Germ (punctOn E y U) (κ → ℂ)) = ↑(t ∘ OffOn.forget i) :=
    congrArg Subtype.val he
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine eventuallyEq_of_forget i (dense_incl hE.isClosed hE.isCartier hU) ?_ ?_
    (Germ.coe_eq.mp he')
  · exact hs.1.mono fun _ hp ↦ continuousAt_pi.mpr fun k ↦ (hp k).continuousAt
  · exact ht.1.mono fun _ hp ↦ continuousAt_pi.mpr fun k ↦ (hp k).continuousAt

#print axioms OffOn.denseRange_forget
#print axioms eventuallyEq_of_forget
#print axioms weightExtra_injective
end Positive.Active.Deng
end
