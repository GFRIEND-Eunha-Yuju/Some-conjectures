import SaturatedEtale
import CoarseShrink
import LocalOrbit

/-! # Smooth étale windows from invariant morphisms of complex atlases

The inverse image of the chosen coarse open is saturated, even when the
prescribed dense open of the object scheme is not. Orbit separation is
used only for the `LocalOrbit` conclusion.
-/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S : Scheme.{0}} {A : Atlas S} {J : ComplexAtlas A} {Z O T : SchFT ℂ}

/-- The object open of a Cartesian restriction of an invariant map is saturated. -/
theorem saturated_of_cartesian {c : J.obj ⟶ Z} {j : O ⟶ Z} {v : T ⟶ J.obj} {g : T ⟶ O}
    (pb : IsPullback v.hom g.hom c.hom j.hom) (hover : A.s ≫ c.hom = A.t ≫ c.hom) :
    ∀ r : A.R, A.s r ∈ range v.hom ↔ A.t r ∈ range v.hom := by
  have hr : range v.hom = c.hom ⁻¹' range j.hom := by
    rw [← Scheme.Pullback.range_fst]
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨pb.isoPullback.hom x, congrArg (fun k ↦ k x) pb.isoPullback_hom_fst⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨pb.isoPullback.inv x, congrArg (fun k ↦ k x) pb.isoPullback_inv_fst⟩
  intro r
  rw [hr, mem_preimage, mem_preimage, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hover]

/-- Shrink the coarse space inside its smooth locus, avoiding the whole
bad image of the prescribed open and of the non-étale locus. -/
theorem SaturatedConnected.smooth_etale_window (hc : SaturatedConnected J)
    (hn : nnNormal A.U) [AlgebraicGeometry.IsReduced Z.X] (c : J.obj ⟶ Z)
    [IsDominant c.hom] [LocallyQuasiFinite c.hom] (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (V : A.U.Opens) (hd : Dense (V : Set A.U)) :
    ∃ (O T : SchFT ℂ) (j : O ⟶ Z) (v : T ⟶ J.obj) (g : T ⟶ O),
      IsPullback v.hom g.hom c.hom j.hom ∧ IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
      IrreducibleSpace O.X ∧ IsAffine O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ DenseRange v.hom ∧ Surjective g.hom ∧
      Etale g.hom ∧ Smooth T.π ∧ range v.hom ⊆ (V : Set A.U) ∧
      (∀ r : A.R, A.s r ∈ range v.hom ↔ A.t r ∈ range v.hom) := by
  have : AlgebraicGeometry.IsIntegral Z.X := hc.integral_coarse hn c.hom hover
  have : LocallyOfFinitePresentation c.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : NoetherianSpace A.U := by
    have : IsSFT J.obj.π := J.objFT
    have := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
    have := QuasiCompact.compactSpace_of_compactSpace J.obj.π
    have : AlgebraicGeometry.IsNoetherian J.obj.X := by constructor
    exact inferInstanceAs (NoetherianSpace J.obj.X)
  let U : A.U.Opens := V ⊓ c.hom.etaleLocus
  have : IsDominant U.ι := by
    have he := hc.dominant_etaleLocus hn c hover
    rw [isDominant_iff, DenseRange, c.hom.etaleLocus.range_ι] at he
    rw [isDominant_iff, DenseRange, U.range_ι]
    exact hd.inter_of_isOpen_left he V.isOpen
  have : Etale (U.ι ≫ c.hom) := (c.hom.le_etaleLocus_iff U).mp inf_le_right
  obtain ⟨O,j,hj,hjd,hi,ha,hs,hq,hcov,hbad⟩ := coarse_shrink (Z := Z) c.hom U
  obtain ⟨T,v,g,pb⟩ := coarse_pullback c j
  have hv : IsOpenImmersion v.hom := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) pb.flip hj
  have hg := coarse_surjective_of_cartesian pb hcov
  have het := coarse_etale_of_cartesian pb U hbad
  have hvd := coarse_dense_of_cartesian pb U (U.ι ≫ c.hom).isOpenMap
  have hr := coarse_range_of_avoid U pb.w hbad
  rw [U.range_ι] at hr
  obtain ⟨x,_⟩ := g.hom.surjective (Classical.arbitrary O.X)
  refine ⟨O,T,j,v,g,pb,hj,hjd,hi,ha,hs,hq,⟨x⟩,hv,hvd,hg,het,?_,fun _ h ↦ (hr h).1,
    saturated_of_cartesian pb hover⟩
  rw [← g.over]
  infer_instance

/-- Orbit separation on complex points passes to the Cartesian window. -/
theorem LocalOrbit.of_cartesian {c : J.obj ⟶ Z} {j : O ⟶ Z} {v : T ⟶ J.obj} {g : T ⟶ O}
    [Mono j.hom] (pb : IsPullback v.hom g.hom c.hom j.hom)
    (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (horb : ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y) :
    LocalOrbit J v g := by
  refine ⟨saturated_of_cartesian pb hover, ?_, ?_⟩
  · intro Y r x y hx hy
    apply (cancel_mono j.hom).mp
    rw [Category.assoc, Category.assoc, ← pb.w, ← Category.assoc, ← Category.assoc, ← hx,
      ← hy, Category.assoc, Category.assoc, hover]
  · intro x y hxy
    apply horb
    apply Subtype.ext
    apply Scheme.pt.ext
    change (x.val.hom ≫ v.hom) ≫ c.hom = (y.val.hom ≫ v.hom) ≫ c.hom
    rw [Category.assoc, Category.assoc, pb.w, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun b : O.ratPt ↦ b.val.hom ≫ j.hom) hxy

/-- Geometric fibres equal to orbits imply separation on complex points. -/
theorem complex_orbits_of_geometric (c : J.obj ⟶ Z)
    (geo : ∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Spec (.of K) ⟶ A.U),
      x ≫ c.hom = y ≫ c.hom → ∃ r : Spec (.of K) ⟶ A.R, r ≫ A.s = x ∧ r ≫ A.t = y) :
    ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y := by
  intro x y hxy
  obtain ⟨r,hs,ht⟩ := geo ℂ x.val.hom y.val.hom (congrArg (fun b : Z.ratPt ↦ b.val.hom) hxy)
  refine ⟨⟨⟨r⟩,?_⟩,Subtype.ext (Scheme.pt.ext hs),Subtype.ext (Scheme.pt.ext ht)⟩
  apply Scheme.pt.ext
  change r ≫ A.s ≫ J.base = _
  rw [← Category.assoc, hs]
  exact congrArg Scheme.pt.hom x.property

#print axioms SaturatedConnected.smooth_etale_window
#print axioms LocalOrbit.of_cartesian
end Positive.Active
end
