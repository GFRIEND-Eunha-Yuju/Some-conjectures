import TestOrbit49Action
import TestProd49ResidualBlowup
import TestIncidence49Cartier
import TestIncidence49
import ResolutionGlue

/-! # Refinements from a projective graph, without equivariant coordinates

The coordinate ideal is often nontrivial on the good open, so it cannot be
symmetrised directly. Remove its common Cartier factor first and symmetrise
the residual ideal instead. No assertion about smoothness upstairs is used. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Whole.Prod49 Positive.TheoremSix Q478.Res.Glue
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] {O W : X.Opens}

/-- The denominator ideal is Cartier on the whole original open and is
trivial on a dense open. Only the latter is required to be a coordinate chart. -/
theorem graph_ideal {σ : Type} (p : Y ⟶ X) (j : Y ⟶ PSpace σ)
    [IsClosedImmersion (prod.lift p j)] (u : O.toScheme ⟶ Y) (hu : u ≫ p = O.ι)
    (h : W ≤ O) (hd : DenseRange W.ι) (s : σ → X.Raw) (hs : ∀ k x, X.RegAt x (s k))
    (I : X.IdealSheafData) (hi : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (X.homOfLE h ≫ u ≫ j) (fun k ↦ W.ι.rawMap (s k))) :
    Dense ((I.support.compl : X.Opens) : Set X) ∧ (I.comap O.ι).IsCartier ∧
      ∃ g : I.blowup ⟶ Y, g ≫ p = I.π := by
  have hw : Dense (W : Set X) := by rwa [DenseRange, W.range_ι] at hd
  refine ⟨hd.mono ?_,(Incidence49.incidence_cartier_of_dense h hw (u ≫ j) s hs I hi hc).2,?_⟩
  · rintro _ ⟨x,rfl⟩ hx
    obtain ⟨k,hk⟩ := hc.exists_isUnit x
    have hx' : x ∈ (I.comap W.ι).support := by rw [support_comap]; exact hx
    apply (I.comap W.ι).mem_support_iff_stalk_ne_top.mp hx'
    rw [stalk_comap_span hi]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k,rfl⟩) hk
  · have e : (X.homOfLE h ≫ u) ≫ p = W.ι := by rw [Category.assoc,hu,X.homOfLE_ι]
    rw [← Category.assoc] at hc
    let D := Incidence49.dominate W.ι hd p j _ e s hs I hi hc
    exact ⟨D.map,D.over⟩

omit [AlgebraicGeometry.IsReduced X] in
/-- Every comparison over the base agrees with the prescribed inverse over O. -/
theorem section_comp {Z : Scheme.{0}} {q : Z ⟶ X} {p : Y ⟶ X}
    [IsIso (q ∣_ O)] [IsIso (p ∣_ O)] {g : Z ⟶ Y} (e : g ≫ p = q) :
    sectionOver q O ≫ g = sectionOver p O := by
  have sq := sectionOver_cartesian p O
  have w : (sectionOver q O ≫ g) ≫ p = (𝟙 _) ≫ O.ι := by
    rw [Category.assoc,e,(sectionOver_cartesian q O).w]
  have h := sq.lift_snd _ _ w
  rw [Category.comp_id] at h
  exact (sq.lift_fst _ _ w).symm.trans (by rw [h,Category.id_comp])

/-- The lift is unique, even if `Y` has other components above the complement. -/
theorem unique_comparison [QuasiCompact O.ι] (hd : Dense (O : Set X)) (K : X.IdealSheafData)
    [IsIso (K.π ∣_ O)] {p : Y ⟶ X} [IsSeparated p] [IsIso (p ∣_ O)]
    (f g : K.blowup ⟶ Y) (hf : f ≫ p = K.π) (hg : g ≫ p = K.π) : f = g := by
  have := isReduced_of_isOpenImmersion O.ι
  have hd' : DenseRange O.ι := by rwa [DenseRange,O.range_ι]
  have := Incidence49.blowup_dense K.isBlowup_π hd' (sectionOver_cartesian K.π O)
  have : QuasiCompact (sectionOver K.π O) := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (sectionOver_cartesian K.π O).flip inferInstance
  have := IsSchemeTheoreticallyDominant.isReduced (sectionOver K.π O)
  exact ext_of_isDominant_of_isSeparated p (hf.trans hg.symm) (sectionOver K.π O)
    ((section_comp (O := O) hf).trans (section_comp (O := O) hg).symm)

variable {k : Type} [Field k] [IsAlgClosed k] {S : Scheme.{0}}
  {B : Atlas S} [GroupoidLaws B] [QuasiCompact B.t]
  {a : X ⟶ B.U} {π : X ⟶ Sp k} [LocallyOfFiniteType π] [IsSeparated π]
  (A : AtlasAction B a π) (b : Sp k ⟶ S) (e : a ≫ B.p = π ≫ b)
  (ho : A.Saturated O) (hd : Dense (O : Set X)) (he : (O : Set X)ᶜ.Finite)
  (hc : ∀ x ∉ O, IsClosed {x})

include b e ho hd he hc in
/-- Replace the graph by an equivariant projective modification, keeping the
original inverse open. This uses no finiteness assumption on the exceptional fibres. -/
theorem refine_graph [IsAffine X] (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ O)]
    (I C : X.IdealSheafData) (hC : C.IsCartier) (hCI : C ≤ I) (hi : (I.comap O.ι).IsCartier)
    (g : I.blowup ⟶ Y) (hg : g ≫ p = I.π) :
    ∃ K : X.IdealSheafData, (∀ x ∈ O, x ∉ K.support) ∧ A.StableCentre K ∧ IsProjective K.π ∧
      IsIso (K.π ∣_ O) ∧ (∃! r : K.blowup ⟶ Y, r ≫ p = K.π) ∧
      ∃ D : AtlasAction B (K.π ≫ a) (K.π ≫ π), D.Equivariant A K.π := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  have hn : ∀ x ∈ O, x ∉ (residual I C).support := fun x hx h ↦
    (mem_support_residual_iff_no_nhds hC hCI x).mp h ⟨O,hx,hi⟩
  obtain ⟨K,d,o,h⟩ := stable_multiple A b e ho he hc _ hn
  have : IsQuasiProjective (𝟙 X) := IsQuasiProjective.of_isImmersion _
  have := K.isBlowup_π.isIso_restrict O o
  have := IsProjective.isProper p
  let r := residualLift hC K.isBlowup_π I.isBlowup_π d ≫ g
  have hr : r ≫ p = K.π := by rw [show r = _ ≫ g from rfl,Category.assoc,hg,residualLift_fac]
  exact ⟨K,o,h,K.isBlowup_π.isProjective (fg _) (𝟙 X),inferInstance,
    ⟨r,hr,fun f hf ↦ unique_comparison hd K f r hf hr⟩,A.blowup_action K.isBlowup_π h⟩

#print axioms graph_ideal
#print axioms section_comp
#print axioms unique_comparison
#print axioms refine_graph
end
end Positive.Whole.IsolatedCentre
