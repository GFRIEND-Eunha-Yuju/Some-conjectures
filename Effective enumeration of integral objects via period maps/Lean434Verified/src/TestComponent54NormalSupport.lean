import TestComponent53NormalRET
import TestComponent52Support

/-! # Support of a window on a normal modification
The modification need not be smooth. Each component touched by the open
contributes its whole closure. The map to the finite part extends over that
clopen by integral lifting, independently of all other components. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Strict46 Strict49 Normal51
/-- The open may meet any subset of the irreducible components. -/
theorem normal_clopen_support {V W : Scheme.{0}} [IsLocallyNoetherian V] (hn : nnNormal V) (d : W ⟶ V) [IsOpenImmersion d] :
    ∃ (U : V.Opens) (_ : IsClosedImmersion U.ι) (i : W ⟶ U.toScheme),
      IsOpenImmersion i ∧ IsDominant i ∧ i ≫ U.ι = d ∧ (U : Set V) = closure (range d) := by
  have op := d.isOpenEmbedding.isOpen_range
  have ho : IsOpen (closure (range d)) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let C := irreducibleComponent x
    have hc := (Scheme.isClopen_component (X := V) (fun y ↦ (hn y).1) (irreducibleComponent_mem_irreducibleComponents x)).2
    refine ⟨C,?_,hc,mem_irreducibleComponent⟩
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx C hc mem_irreducibleComponent
    intro z hz
    rw [mem_closure_iff]
    intro T ht hzt
    have hC : IsIrreducible C := isIrreducible_irreducibleComponent
    obtain ⟨u,_,hu,hu'⟩ := hC.2 T (range d) ht op ⟨z,hz,hzt⟩ ⟨y,hy,hy'⟩
    exact ⟨u,hu,hu'⟩
  let U : V.Opens := ⟨closure (range d),ho⟩
  have sd : range d ⊆ range U.ι := by rw [U.range_ι]; exact subset_closure
  let i := IsOpenImmersion.lift U.ι d sd
  have hi : i ≫ U.ι = d := IsOpenImmersion.lift_fac ..
  refine ⟨U,.of_isPreimmersion _ (by rw [U.range_ι]; exact isClosed_closure),i,by infer_instance,
    ⟨?_⟩,hi,rfl⟩
  intro z
  rw [U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  rw [← Set.range_comp,show (⇑U.ι ∘ ⇑i) = ⇑(i ≫ U.ι) from rfl,hi]
  exact z.property

variable {X M : Scheme.{0}} {π : X ⟶ Sp ℂ} [IsSFT π] {p : M ⟶ X}
  [IsIso (p ∣_ π.smoothLocus)] [IsSFT (p ≫ π)]
  {T B : SchFT ℂ}

/-- The support is both closed and open, even if singular. -/
theorem normal_support (hn : nnNormal M) (t : T ⟶ B) (k : B.X ⟶ X) [IsFinite k] (hk : k ≫ π = B.π)
    [IsOpenImmersion (t.hom ≫ k)] (hr : range (t.hom ≫ k) ⊆ (π.smoothLocus : Set X)) :
    ∃ (U : M.Opens) (_ : IsClosedImmersion U.ι) (j : T.X ⟶ U.toScheme) (q : U.toScheme ⟶ B.X),
      IsOpenImmersion j ∧ IsDominant j ∧ j ≫ q = t.hom ∧ q ≫ k = U.ι ≫ p ∧
      q ≫ B.π = U.ι ≫ p ≫ π ∧ j ≫ U.ι ≫ p = t.hom ≫ k := by
  let O := π.smoothLocus
  let w := IsOpenImmersion.lift O.ι (t.hom ≫ k) (by rw [O.range_ι]; exact hr)
  let d := w ≫ sectionOver p O
  have hd : d ≫ p = t.hom ≫ k := by
    unfold d
    rw [Category.assoc,(sectionOver_cartesian p O).w,Category.id_comp]
    exact IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (sectionOver p O) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (sectionOver_cartesian p O).flip inferInstance
  have : IsOpenImmersion d := by unfold d w; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ π)
  obtain ⟨U,hU,j,hj,dj,je,-⟩ := normal_clopen_support hn d
  let σ := U.ι ≫ p ≫ π
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  have ll := normal_open_llp (nnNormal_of_open U.ι hn) j
  have fac : j ≫ U.ι ≫ p = t.hom ≫ k := by rw [← Category.assoc,je,hd]
  obtain ⟨q,hq,eq⟩ := ll.lift (i := k) (a := t.hom) (b := U.ι ≫ p) fac.symm
  refine ⟨U,hU,j,q,hj,dj,hq,eq,?_,fac⟩
  rw [← hk,← Category.assoc,eq,Category.assoc]

#print axioms normal_clopen_support
#print axioms normal_support
end Positive.Whole.Component52
end
