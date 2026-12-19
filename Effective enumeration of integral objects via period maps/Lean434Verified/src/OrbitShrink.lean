import OrbitFinite

/-! # Extract a smooth quotient from any local orbit-separating morphism

Pass to the scheme-theoretic image and use the closed relation on the
restricted atlas. No properness, dominance, or étaleness of the original
comparison map is required. The prescribed open is imposed only at the end.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A} {Z X O T : SchFT ℂ}

/-- Normality turns saturated connectedness into a generic property. -/
theorem SaturatedConnected.on_open (hc : SaturatedConnected J) (hn : nnNormal A.U)
    (e : X ⟶ J.obj) [IsOpenImmersion e.hom] [Nonempty X.X]
    (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom) :
    SaturatedConnected (RestrictedAtlas.complex J e h) := by
  refine ⟨inferInstanceAs (Nonempty X.X),?_⟩
  intro W hw hs hne
  have mem (y : X.X) : e.hom y ∈ e.hom '' W ↔ y ∈ W := by
    refine ⟨?_, fun hy ↦ ⟨y,hy,rfl⟩⟩
    rintro ⟨z,hz,he⟩
    exact e.hom.injective he ▸ hz
  have sat (r : A.R) : A.s r ∈ e.hom '' W ↔ A.t r ∈ e.hom '' W := by
    by_cases hr : r ∈ A.t ⁻¹' range e.hom
    · rw [← Scheme.Pullback.range_fst] at hr
      obtain ⟨b,rfl⟩ := hr
      change A.s (RestrictedAtlas.ι J e b) ∈ _ ↔ A.t (RestrictedAtlas.ι J e b) ∈ _
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← RestrictedAtlas.s_fac J e h,
        ← RestrictedAtlas.t_fac J e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, mem, mem]
      exact hs b
    · have hr' : r ∉ A.s ⁻¹' range e.hom := by rwa [h]
      exact iff_of_false (fun m ↦ hr' (image_subset_range _ _ m))
        (fun m ↦ hr (image_subset_range _ _ m))
  have hd := hc.dense_of_isOpen (fun x ↦ (hn x).1) (e.hom.isOpenMap _ hw.isOpen)
    (hne.image e.hom) sat
  have he := hd.preimage e.hom.isOpenMap
  rw [preimage_image_eq _ e.hom.injective] at he
  exact eq_univ_of_forall fun x ↦ hw.isClosed.closure_subset (he x)

/-- The original map can be any invariant morphism separating orbits.
The theorem supplies the geometric image used in the shrink. -/
theorem SaturatedConnected.shrink_comparison (hc : SaturatedConnected J)
    (hp : J.base = A.p) (hn : nnNormal A.U)
    (a : J.obj ⟶ Z) (ha : A.s ≫ a.hom = A.t ≫ a.hom)
    (ho : ∀ x y : J.obj.ratPt, a.pt x = a.pt y → ∃ r, J.source r = x ∧ J.target r = y)
    (V : A.U.Opens) (hd : Dense (V : Set A.U)) :
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (V : Set A.U) ∧ LocalOrbit J v g := by
  have : AlgebraicGeometry.IsReduced J.obj.X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (A.U.presheaf.stalk x) := (hn x).1
    infer_instance
  have : QuasiCompact a.hom := by
    have : IsSFT J.obj.π := J.objFT
    have := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
    have := QuasiCompact.compactSpace_of_compactSpace J.obj.π
    have : AlgebraicGeometry.IsNoetherian J.obj.X := by constructor
    infer_instance
  have : IsSFT (a.hom.imageι ≫ Z.π) := by constructor
  let Y : SchFT ℂ := ⟨_, a.hom.imageι ≫ Z.π⟩
  let i : Y ⟶ Z := ⟨a.hom.imageι,rfl⟩
  let c : J.obj ⟶ Y := ⟨a.hom.toImage,by
    change _ ≫ a.hom.imageι ≫ Z.π = _
    rw [← Category.assoc, a.hom.toImage_imageι, a.over]⟩
  have : AlgebraicGeometry.IsReduced Y.X := IsSchemeTheoreticallyDominant.isReduced a.hom.toImage
  have : IsDominant c.hom := inferInstanceAs (IsDominant a.hom.toImage)
  have hci : c.hom ≫ i.hom = a.hom := a.hom.toImage_imageι
  have hinv : A.s ≫ c.hom = A.t ≫ c.hom := by
    have : Mono i.hom := inferInstanceAs (Mono a.hom.imageι)
    apply (cancel_mono i.hom).mp
    rw [Category.assoc,Category.assoc,hci,ha]
  have horb (x y : J.obj.ratPt) (he : c.pt x = c.pt y) : ∃ r, J.source r = x ∧ J.target r = y := by
    apply ho
    apply Subtype.ext
    apply Scheme.pt.ext
    change x.val.hom ≫ a.hom = y.val.hom ≫ a.hom
    rw [← hci,← Category.assoc,← Category.assoc]
    exact congrArg (fun b : Y.ratPt ↦ b.val.hom ≫ i.hom) he
  have := locallyQuasiFinite_of_orbits J hp c hinv horb
  obtain ⟨O,T,j,v,g,pb,hj,_,_,_,hs,hq,ht,hv,_,hg,het,_,hr,_⟩ :=
    hc.smooth_etale_window hn c hinv V hd
  exact ⟨O,T,v,g,ht,hv,hg,het,hs,hq,hr,LocalOrbit.of_cartesian pb hinv horb⟩

#print axioms SaturatedConnected.on_open
#print axioms SaturatedConnected.shrink_comparison
end Positive.Active
end
