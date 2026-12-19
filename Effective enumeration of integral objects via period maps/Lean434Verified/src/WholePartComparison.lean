import WholePartPatch
import WholeComplexSpecialization
import WholeSmoothDescent

/-! # From a patch on a part to a window on a specified complex model

The RET cover has already been completed over every component. Changing the
presentation of the normalization only changes the projection of this cover.
Equivariance of a comparison over the node follows by uniqueness on a dense
open of the arrow scheme; it is not part of the normalization comparison input.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 750000

variable {S : Scheme.{0}} {D : Atlas S}

namespace ComplexWindow
variable {X Y : Scheme.{0}} {a : X ⟶ D.U} {b : Y ⟶ D.U} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
  {C : AtlasAction D a π} {E : AtlasAction D b ρ} {R : X.Opens} {T : Y.Opens}

/-- Postcompose the *whole* cover. Neither the open nor the map to the general
 type model changes. The anchor identity follows from equivariance. -/
theorem push (h : ComplexWindow C R) {j : X ⟶ Y} [IsFinite j] [Etale j] [Surjective j]
    (hj : C.Equivariant E j) (hπ : j ≫ ρ = π) (hr : R ≤ j ⁻¹ᵁ T) : ComplexWindow E T := by
  have ha := hj.anchor
  subst a π
  obtain ⟨V,q,hf,het,hs,A,hq,U,hn,hu,hle,W,hsm,hpr,hi,hd,hbig,g,hg,hinv,eg⟩ := h
  refine ⟨V,q ≫ j,inferInstance,inferInstance,inferInstance,?_⟩
  rw [Category.assoc q j b, Category.assoc q j ρ, Scheme.Hom.comp_preimage]
  refine ⟨A,?_,U,hn,hu,hle.trans (q.preimage_mono hr),W,hsm,hpr,hi,hd,hbig,g,hg,hinv,eg⟩
  intro P r x y hc
  simpa only [Category.assoc] using hj (hq hc)

/-- A window is independent of the equivariant presentation over `ℂ`. -/
theorem iso_iff (i : X ≅ Y) (hi : C.Equivariant E i.hom) (hπ : i.hom ≫ ρ = π)
    (T : Y.Opens) : ComplexWindow C (i.hom ⁻¹ᵁ T) ↔ ComplexWindow E T := by
  refine ⟨fun h ↦ h.push hi hπ le_rfl, fun h ↦ ?_⟩
  have hj : E.Equivariant C i.inv := by
    intro P r x y hc
    apply hi.carries_iff.mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc
  apply h.push hj
  · rw [← hπ, Iso.inv_hom_id_assoc]
  · rw [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage]

variable {B X₀ : Scheme.{0}} {d : X₀ ⟶ D.U} {σ : X₀ ⟶ B} {A : AtlasAction D d σ}
  {u : X ⟶ X₀} {v : Y ⟶ X₀} {t : Sp ℂ ⟶ B}

/-- The canonical isomorphism between two cartesian presentations preserves
transport, even if their anchors are not definitionally the same. -/
theorem comparison_equivariant (sx : IsPullback u π σ t) (sy : IsPullback v ρ σ t)
    (hu : (C.compBase t).Equivariant A u) (hv : (E.compBase t).Equivariant A v) :
    C.Equivariant E (IsPullback.isoIsPullback _ _ sx sy).hom := by
  have hb := hv.anchor
  subst b
  rw [A.baseChange_unique sy E hv]
  intro P r x y hc
  apply (A.carries_baseChange_iff sy).mpr
  simp only [Category.assoc, IsPullback.isoIsPullback_hom_fst, IsPullback.isoIsPullback_hom_snd]
  exact ⟨hu hc,(C.ends hc).2.2⟩

/-- Transfer between any two cartesian models of the same action. -/
theorem cartesian_iff (sx : IsPullback u π σ t) (sy : IsPullback v ρ σ t)
    (hu : (C.compBase t).Equivariant A u) (hv : (E.compBase t).Equivariant A v)
    (R₀ : X₀.Opens) : ComplexWindow C (u ⁻¹ᵁ R₀) ↔ ComplexWindow E (v ⁻¹ᵁ R₀) := by
  have h := iso_iff _ (comparison_equivariant sx sy hu hv)
    (IsPullback.isoIsPullback_hom_snd _ _ sx sy) (v ⁻¹ᵁ R₀)
  rwa [← Scheme.Hom.comp_preimage, IsPullback.isoIsPullback_hom_fst] at h

end ComplexWindow

namespace NormalModification
attribute [local instance] NormalModification.qc

section Extraction
variable {Z : Scheme.{0}} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} {M : NormalModification A} [IsAffine Z] [GroupoidLaws D]
  {e : π ≫ b = a ≫ D.p} [LocallyOfFiniteType π] {C : Positive.Active.Part (M.complex e)}
  {E G : Type} [TopologicalSpace E] [Group G]
  {f : E → C.complex.obj.ratPt} {d : G → E → E} {l : C.complex.arr.ratPt → E → E}
  {z : E} {H : Subgroup G} {c : Q478.Cover.FiniteImage H}
  {W : C.complex.ActionModel f d l z c}

/-- Forget the coproduct witnesses, not any component of its domain. The
second image bound is exactly the bound on the allowed open of the node. -/
theorem PartPatch.complexWindow {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (h : M.PartPatch e C W Y) (hd : 0 < topologicalKrullDim Y.X) (hb : Big (canonical Y.π)) :
    ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  obtain ⟨K,_,_,hf,het,hs,B,he,_,_,L,hl,hn,_,hr,g,hg,eg,hi⟩ := h
  refine ⟨_,_,hf,het,hs,B,he,L,hn,hl,?_,Y,inferInstance,inferInstance,inferInstance,
    hd,hb,g,hg,hi,?_⟩
  · intro x hx
    exact hr ⟨⟨x,hx⟩,rfl⟩
  · simpa only [Category.assoc] using eg

end Extraction

section Frames
open Positive.PathGeneration Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SelectedFrame.Restriction.top

/-- The one-sheet criterion on the selected part supplies a window on the
whole normalization. The finite quotient and its RET model are internal. -/
theorem window_of_hasSheet {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
    {b : Sp ℂ ⟶ S} {A : AtlasAction D a π} (M : NormalModification A)
    [IsAffine Z] [GroupoidLaws D] (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π]
    (C : Positive.Active.Part (M.complex e)) (P : FinitePatch C.complex)
    {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {I : Model E₁} {G₁ H₁ : Type} [Group G₁] [Countable G₁] [MulAction G₁ (Flag I)]
    [AddCommGroup H₁] [Module ℝ H₁] [FiniteDimensional ℝ H₁] [DistribMulAction G₁ H₁]
    [SMulCommClass G₁ ℝ H₁] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
    {f₁ : C.complex.obj ⟶ J₀.obj} {F : SelectedFrame G₁ H₁ L f₁ P} (r : F.Restriction)
    (good : r.HasSheet) : ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  obtain ⟨ι,W,Y,hsm,hi,hpr,hd,hb,h⟩ := M.part_patch_of_hasSheet e C P r good
  exact h.complexWindow hd hb

end Frames

section Comparison
variable {K F : Type} [Field K] [Field F] {Z₀ Z : Scheme.{0}}
  {a₀ : Z₀ ⟶ D.U} {a : Z ⟶ D.U} {π₀ : Z₀ ⟶ Sp K} {π : Z ⟶ Sp F}
  {A₀ : AtlasAction D a₀ π₀} {A : AtlasAction D a π}
  (M₀ : NormalModification A₀) (M : NormalModification A) [GroupoidLaws D]
  {u : Z ⟶ Z₀} {t : Sp F ⟶ Sp K} {v : M.O.ι.normalization ⟶ M₀.O.ι.normalization}
local notation "p₀" => M₀.O.ι.fromNormalization
local notation "p" => M.O.ι.fromNormalization

/-- For a comparison over an equivariant map of nodes, commutation with the
projections and inclusion of the smooth opens suffice. No cartesianness or
normality under field extension is needed for this arrow identity. -/
theorem comparison_equivariant (hu : (A.compBase t).Equivariant A₀ u)
    (hv : v ≫ p₀ = p ≫ u) (ho : M.O ≤ u ⁻¹ᵁ M₀.O) :
    (M.action.compBase t).Equivariant M₀.action v := by
  have ha : v ≫ p₀ ≫ a₀ = p ≫ a := by rw [← Category.assoc,hv,Category.assoc,hu.anchor]
  let k := actionPullbackMap D.t (p₀ ≫ a₀) v ha
  have hk := M₀.action.on_arrows k
  rw [actionPullbackMap_fst,actionPullbackMap_snd] at hk
  have eq : k ≫ M₀.action.act = M.action.act ≫ v := by
    have := M.smooth
    have := Smooth.isReduced (M.O.ι ≫ π)
    have := M.action.source_etale
    have hd : Dense ((v ≫ p₀) ⁻¹' (M₀.O : Set Z₀)) := by
      rw [hv]
      exact (norm_dense M.O).mono (fun _ hx ↦ ho hx)
    symm
    apply norm_ext_precomp_etale M₀.O M.action.act hd
    have e₁ := hu (M.equivariant M.action.universal_carries)
    have e₂ := M₀.equivariant hk
    rw [Category.assoc _ v p₀,hv,← Category.assoc _ p u] at e₂ ⊢
    exact A₀.unique e₁ e₂
  intro P r x y hc
  exact M.action.projects ha eq hc

end Comparison
end NormalModification

#print axioms ComplexWindow.push
#print axioms ComplexWindow.iso_iff
#print axioms ComplexWindow.comparison_equivariant
#print axioms ComplexWindow.cartesian_iff
#print axioms NormalModification.PartPatch.complexWindow
#print axioms NormalModification.window_of_hasSheet
#print axioms NormalModification.comparison_equivariant
end
end Positive.Whole
