import NormalComponent
import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-! # Minimal clopen restrictions and irreducibility of a coarse image

We use only the two endpoint maps for saturation. On a normal object scheme
closure preserves saturated opens, since both endpoints are étale and the
irreducible components are open. This gives irreducibility for any dominant
map constant on arrows.
-/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S : Scheme.{0}} {A : Atlas S}

/-- On the object scheme of this atlas the only nonempty clopen stable under
all scheme-theoretic arrows is the whole scheme. We also require an object. -/
def SaturatedConnected (J : ComplexAtlas A) : Prop :=
  Nonempty J.obj.X ∧ ∀ W : Set A.U, IsClopen W →
    (∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) → W.Nonempty → W = univ

theorem SaturatedConnected.eq_empty_or_univ {J : ComplexAtlas A} (hc : SaturatedConnected J)
    (W : Set A.U) (hw : IsClopen W) (hs : ∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) :
    W = ∅ ∨ W = univ := by
  by_cases hn : W.Nonempty
  · exact Or.inr (hc.2 W hw hs hn)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

/-- Minimality in the ambient atlas implies saturated connectedness for the
actual restricted arrows. The target pullback lifts every arrow over the part. -/
theorem saturatedConnected_restricted (J : ComplexAtlas A) {X : SchFT ℂ} (e : X ⟶ J.obj)
    [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom) (hn : (range e.hom).Nonempty)
    (hmin : ∀ W : Set A.U, IsClopen W → (∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) →
      W ⊆ range e.hom → W.Nonempty → W = range e.hom) :
    SaturatedConnected (RestrictedAtlas.complex J e h) := by
  obtain ⟨_,x,rfl⟩ := hn
  refine ⟨⟨x⟩, ?_⟩
  intro W hw hs hne
  have mem (y : X.X) : e.hom y ∈ e.hom '' W ↔ y ∈ W := by
    refine ⟨?_, fun hy ↦ ⟨y,hy,rfl⟩⟩
    rintro ⟨z,hz,he⟩
    exact e.hom.injective he ▸ hz
  have cl : IsClopen (e.hom '' W) :=
    ⟨e.hom.isClosedMap _ hw.isClosed, e.hom.isOpenMap _ hw.isOpen⟩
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
  have heq := hmin _ cl sat (image_subset_range _ _) (hne.image e.hom)
  exact eq_univ_of_forall fun y ↦ (mem y).mp (heq.symm ▸ mem_range_self y)

/-- A minimal saturated clopen through any specified object, including when
all components have dimension zero. -/
theorem exists_minimal_part_through (J : ComplexAtlas A) (x : A.U) :
    ∃ (X : SchFT ℂ) (e : X ⟶ J.obj) (_ : IsOpenImmersion e.hom)
      (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom),
      IsClosedImmersion e.hom ∧ x ∈ range e.hom ∧
      (∀ W : Set A.U, IsClopen W → (∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) →
        W ⊆ range e.hom → W.Nonempty → W = range e.hom) ∧
      SaturatedConnected (RestrictedAtlas.complex J e h) := by
  have : IsSFT J.obj.π := J.objFT
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
  have : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace J.obj.π
  have : AlgebraicGeometry.IsNoetherian A.U := by constructor
  obtain ⟨C,hc,hx,hs,hle⟩ := exists_least_saturated_clopen A.s A.t x
  let U : A.U.Opens := ⟨C,hc.isOpen⟩
  let e := J.obj.openImm U
  have ho : IsOpenImmersion e.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have hr : range e.hom = C := U.range_ι
  have hcl : IsClosedImmersion e.hom := IsClosedImmersion.of_isPreimmersion e.hom
    (hr.symm ▸ hc.isClosed)
  have he : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom := by rw [hr]; exact Set.ext hs
  have hmin : ∀ W : Set A.U, IsClopen W → (∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) →
      W ⊆ range e.hom → W.Nonempty → W = range e.hom := by
    rw [hr]
    intro W hw hsw hsub hn
    apply Subset.antisymm hsub
    apply hle W hw hsw
    by_contra h
    obtain ⟨w,hw'⟩ := hn
    exact hle Wᶜ hw.compl (fun r ↦ not_congr (hsw r)) h (hsub hw') hw'
  have hx' : x ∈ range e.hom := hr.symm ▸ hx
  exact ⟨_,e,ho,he,hcl,hx',hmin,saturatedConnected_restricted J e he ⟨x,hx'⟩ hmin⟩

/-- Choose the part to have positive dimension while retaining minimality
among *all* nonempty saturated clopens. -/
theorem exists_positive_minimal_part (J : ComplexAtlas A) (hpos : 0 < topologicalKrullDim A.U) :
    ∃ (X : SchFT ℂ) (e : X ⟶ J.obj) (_ : IsOpenImmersion e.hom)
      (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom),
      IsClosedImmersion e.hom ∧ 0 < topologicalKrullDim X.X ∧
      SaturatedConnected (RestrictedAtlas.complex J e h) := by
  obtain ⟨x,hx⟩ := exists_positive_neighbourhood_point hpos
  obtain ⟨X,e,ho,h,hcl,he,_,hm⟩ := exists_minimal_part_through J x
  refine ⟨X,e,ho,h,hcl,?_,hm⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.isOpenEmbedding.toIsEmbedding.toHomeomorph.isHomeomorph]
  exact hx _ e.hom.isOpenEmbedding.isOpen_range he

/-- A component meeting an open lies in its closure. Stalkwise domains make
these components open neighbourhoods, so the closure is open as well. -/
theorem isOpen_closure_of_stalk_domains {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hd : ∀ x : X, IsDomain (X.Os x)) {U : Set X} (ho : IsOpen U) :
    IsOpen (closure U) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hc := Scheme.isClopen_component hd (irreducibleComponent_mem_irreducibleComponents x)
  have hn := mem_closure_iff.mp hx _ hc.isOpen mem_irreducibleComponent
  exact ⟨irreducibleComponent x,
    (subset_closure_inter_of_isPreirreducible_of_isOpen
      isIrreducible_irreducibleComponent.2 ho hn).trans (closure_mono inter_subset_right),
    hc.isOpen, mem_irreducibleComponent⟩

namespace SaturatedConnected
variable {J : ComplexAtlas A} (hc : SaturatedConnected J)
include hc

/-- Both endpoints are open. Thus the closure is still saturated, and
minimality forces a nonempty saturated open to be dense. -/
theorem dense_of_isOpen (hd : ∀ x : A.U, IsDomain (A.U.Os x))
    {U : Set A.U} (ho : IsOpen U) (hne : U.Nonempty)
    (hs : ∀ r : A.R, A.s r ∈ U ↔ A.t r ∈ U) : Dense U := by
  have : IsSFT J.obj.π := J.objFT
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
  have he : A.s ⁻¹' closure U = A.t ⁻¹' closure U := by
    rw [A.s.isOpenMap.preimage_closure_eq_closure_preimage A.s.continuous,
      A.t.isOpenMap.preimage_closure_eq_closure_preimage A.t.continuous,
      show A.s ⁻¹' U = A.t ⁻¹' U from Set.ext hs]
  have hcl : IsClopen (closure U) := ⟨isClosed_closure,isOpen_closure_of_stalk_domains hd ho⟩
  exact dense_iff_closure_eq.mpr (hc.2 _ hcl (Set.ext_iff.mp he) (hne.mono subset_closure))

/-- The target need only be a topological space. Dominance and invariance
suffice, without imposing any condition on the fibres. -/
theorem irreducible_of_invariant (hd : ∀ x : A.U, IsDomain (A.U.Os x))
    {Y : Type*} [TopologicalSpace Y] (p : A.U → Y) (hp : Continuous p) (hr : DenseRange p)
    (hs : ∀ r : A.R, p (A.s r) = p (A.t r)) : IrreducibleSpace Y := by
  have : PreirreducibleSpace Y := by
    apply (preirreducibleSpace_iff_open_dense Y).mpr
    intro U ho hne
    have hn : (p ⁻¹' U).Nonempty := hr.exists_mem_open ho hne
    have hd' := hc.dense_of_isOpen hd (ho.preimage hp) hn (fun r ↦ by
      simp only [mem_preimage, hs r])
    exact (hr.dense_image hp hd').mono (image_preimage_subset _ _)
  exact ⟨hc.1.map p⟩

/-- A dominant coarse map out of the saturated connected normal atlas has
irreducible target. No normality or reducedness of the quotient is used. -/
theorem irreducible_coarse (hn : nnNormal A.U) {Z : Scheme.{0}}
    (c : A.U ⟶ Z) [IsDominant c] (hover : A.s ≫ c = A.t ≫ c) : IrreducibleSpace Z := by
  apply hc.irreducible_of_invariant (fun x ↦ (hn x).1) c c.continuous c.denseRange
  intro r
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hover]

/-- In particular a reduced coarse target satisfies the integrality
assumption used to shrink to a smooth affine open. -/
theorem integral_coarse (hn : nnNormal A.U) {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z]
    (c : A.U ⟶ Z) [IsDominant c] (hover : A.s ≫ c = A.t ≫ c) : AlgebraicGeometry.IsIntegral Z :=
  (isIntegral_iff_irreducibleSpace_and_isReduced Z).mpr
    ⟨hc.irreducible_coarse hn c hover, inferInstance⟩

/-- Schematic dominance transfers reducedness from the normal atlas. -/
theorem integral_of_schemeDominant (hn : nnNormal A.U) {Z : Scheme.{0}}
    (c : A.U ⟶ Z) [QuasiCompact c] [IsSchemeTheoreticallyDominant c]
    (hover : A.s ≫ c = A.t ≫ c) : AlgebraicGeometry.IsIntegral Z := by
  have : AlgebraicGeometry.IsReduced A.U := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (A.U.presheaf.stalk x) := (hn x).1
    infer_instance
  have := IsSchemeTheoreticallyDominant.isReduced c
  exact hc.integral_coarse hn c hover

/-- An invariant map into an arbitrary ambient space has integral schematic
image, even if it misses entire components of the target. -/
theorem integral_image (hn : nnNormal A.U) {Z : Scheme.{0}}
    (c : A.U ⟶ Z) [QuasiCompact c] (hover : A.s ≫ c = A.t ≫ c) :
    AlgebraicGeometry.IsIntegral c.image := by
  apply hc.integral_of_schemeDominant hn c.toImage
  apply (cancel_mono c.imageι).mp
  rw [Category.assoc, Category.assoc, c.toImage_imageι, hover]
end SaturatedConnected

/-- A categorical quotient in complex schemes of separated finite type is
schematically dominant. Its map to its scheme-theoretic image is invariant,
so the universal property splits the closed immersion of that image. -/
theorem schemeDominant_of_coequalizer {J : ComplexAtlas A} {Z : SchFT ℂ}
    (c : J.obj ⟶ Z) (h : J.src ≫ c = J.tgt ≫ c) (hq : IsColimit (Cofork.ofπ c h)) :
    IsSchemeTheoreticallyDominant c.hom := by
  have : IsSFT (c.hom.imageι ≫ Z.π) := by constructor
  let T : SchFT ℂ := ⟨_, c.hom.imageι ≫ Z.π⟩
  let j : T ⟶ Z := ⟨c.hom.imageι, rfl⟩
  let p : J.obj ⟶ T := ⟨c.hom.toImage, by
    change c.hom.toImage ≫ c.hom.imageι ≫ Z.π = J.obj.π
    rw [← Category.assoc, c.hom.toImage_imageι, c.over]⟩
  have hp : p ≫ j = c := SFT.Hom.ext c.hom.toImage_imageι
  have hs : J.src ≫ p = J.tgt ≫ p := by
    apply SFT.Hom.ext
    apply (cancel_mono c.hom.imageι).mp
    exact congrArg (fun b : J.arr ⟶ Z ↦ b.hom) (show (J.src ≫ p) ≫ j = (J.tgt ≫ p) ≫ j by
      rw [Category.assoc, Category.assoc, hp, h])
  obtain ⟨d,hd⟩ := Cofork.IsColimit.desc' hq p hs
  have : Epi c := Cofork.IsColimit.epi hq
  have hd' : c ≫ d = p := hd
  have he : d ≫ j = 𝟙 Z := by
    apply (cancel_epi c).mp
    rw [← Category.assoc, hd', hp, Category.comp_id]
  have hr : d.hom ≫ c.hom.imageι = 𝟙 Z.X := congrArg (fun b : Z ⟶ Z ↦ b.hom) he
  have hi : IsIso c.hom.imageι := by
    refine ⟨d.hom, (cancel_mono c.hom.imageι).mp ?_, hr⟩
    rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  exact ⟨(Scheme.isIso_subschemeι_iff_eq_bot c.hom.ker).mp hi⟩

/-- A genuine coequalizer of the two arrows has integral target, with no
separate dominance, surjectivity or reducedness hypotheses. -/
theorem SaturatedConnected.integral_of_coequalizer {J : ComplexAtlas A}
    (hc : SaturatedConnected J) (hn : nnNormal A.U) {Z : SchFT ℂ}
    (c : J.obj ⟶ Z) (h : J.src ≫ c = J.tgt ≫ c) (hq : IsColimit (Cofork.ofπ c h)) :
    AlgebraicGeometry.IsIntegral Z.X := by
  have := schemeDominant_of_coequalizer c h hq
  exact hc.integral_of_schemeDominant hn c.hom (congrArg (fun b : J.arr ⟶ Z ↦ b.hom) h)

namespace Part
variable {J : ComplexAtlas A} (C : Part J)

/-- Apply the restriction theorem to the part selected by `exists_part`. -/
theorem saturatedConnected : SaturatedConnected C.complex := by
  obtain ⟨x,_⟩ := exists_positive_neighbourhood_point C.pos
  exact saturatedConnected_restricted J C.e C.sat ⟨_,mem_range_self x⟩ C.minimal

/-- Internal minimality, explicitly in terms of the two restricted maps. -/
theorem eq_empty_or_univ (W : Set C.atlas.U) (hw : IsClopen W)
    (hs : ∀ r : C.atlas.R, C.atlas.s r ∈ W ↔ C.atlas.t r ∈ W) :
    W = ∅ ∨ W = univ := C.saturatedConnected.eq_empty_or_univ W hw hs

/-- Here normality is supplied on the original object scheme. -/
theorem irreducible_coarse (hn : nnNormal A.U) {Z : SchFT ℂ}
    (c : C.complex.obj ⟶ Z) [IsDominant c.hom]
    (hover : C.atlas.s ≫ c.hom = C.atlas.t ≫ c.hom) : IrreducibleSpace Z.X :=
  C.saturatedConnected.irreducible_coarse (nnNormal_of_open C.e.hom hn) c.hom hover

/-- The closed image is integral for every invariant map of the chosen part. -/
theorem integral_image (hn : nnNormal A.U) {Z : SchFT ℂ}
    (c : C.complex.obj ⟶ Z) (hover : C.atlas.s ≫ c.hom = C.atlas.t ≫ c.hom) :
    AlgebraicGeometry.IsIntegral c.hom.image :=
  C.saturatedConnected.integral_image (nnNormal_of_open C.e.hom hn) c.hom hover

/-- The integrality input for a categorical coarse quotient of the part. -/
theorem integral_of_coequalizer (hn : nnNormal A.U) {Z : SchFT ℂ}
    (c : C.complex.obj ⟶ Z) (h : C.complex.src ≫ c = C.complex.tgt ≫ c)
    (hq : IsColimit (Cofork.ofπ c h)) : AlgebraicGeometry.IsIntegral Z.X :=
  C.saturatedConnected.integral_of_coequalizer (nnNormal_of_open C.e.hom hn) c h hq
end Part

#print axioms exists_minimal_part_through
#print axioms exists_positive_minimal_part
#print axioms Part.eq_empty_or_univ
#print axioms Part.irreducible_coarse
#print axioms Part.integral_image
#print axioms Part.integral_of_coequalizer
end Positive.Active
end
