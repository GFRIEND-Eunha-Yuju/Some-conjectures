import FiniteRelativeStep

/-! # Cartesian refinements of a fixed finite étale quotient window

The upper open is the entire inverse image of the lower one. This allows
one to impose independent open conditions on the atlas and on the quotient
while keeping the original finite cover and its orbit comparison.
-/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Bridge434.Cech OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
namespace FinitePatch
attribute [local instance] ne inc onto et sm qp fin irr aff smT affT

/-- Both open immersions into a fixed patch, including the comparison with
its atlas map and the Cartesian square of the finite étale covers. -/
structure Shrink (P : FinitePatch J) where
  patch : FinitePatch J
  j : patch.O ⟶ P.O
  u : patch.T ⟶ P.T
  [baseOpen : IsOpenImmersion j.hom]
  [chartOpen : IsOpenImmersion u.hom]
  baseDense : DenseRange j.hom
  chartDense : DenseRange u.hom
  square : IsPullback u.hom patch.g.hom P.g.hom j.hom
  v_eq : patch.v = u ≫ P.v

attribute [local instance] Shrink.baseOpen Shrink.chartOpen
variable {P : FinitePatch J}

theorem Shrink.comm (H : P.Shrink) : H.u ≫ P.g = H.patch.g ≫ H.j :=
  SFT.Hom.ext H.square.w

/-- The refinement retains every point above the selected open. -/
theorem Shrink.range_chart (H : P.Shrink) : range H.u.hom = P.g.hom ⁻¹' range H.j.hom := by
  rw [← Scheme.Pullback.range_fst]
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨H.square.isoPullback.hom x, congrArg (fun k ↦ k x) H.square.isoPullback_hom_fst⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨H.square.isoPullback.inv x, congrArg (fun k ↦ k x) H.square.isoPullback_inv_fst⟩

/-- Every geometric point of a retained scheme fibre is retained together
with the other points of that fibre. -/
theorem Shrink.mem_iff (K : P.Shrink) {x y : P.T.X} (h : P.g.hom x = P.g.hom y) :
    x ∈ range K.u.hom ↔ y ∈ range K.u.hom := by
  rw [K.range_chart, mem_preimage, mem_preimage, h]

/-- The equivalence relation on complex points is unchanged. -/
theorem Shrink.same_fibre (K : P.Shrink) (x y : K.patch.T.ratPt) :
    K.patch.g.pt x = K.patch.g.pt y ↔ P.g.pt (K.u.pt x) = P.g.pt (K.u.pt y) := by
  rw [← SFT.pt_comp, ← SFT.pt_comp, K.comm, SFT.pt_comp, SFT.pt_comp]
  exact (K.j.isOpenEmbedding_pt _).injective.eq_iff.symm

/-- A comparison immersive on the original chart stays immersive. -/
theorem Shrink.immersion (H : P.Shrink) {Z : SchFT ℂ} (f : J.obj ⟶ Z)
    [IsImmersion (P.v ≫ f).hom] : IsImmersion (H.patch.v ≫ f).hom := by
  rw [H.v_eq, Category.assoc, SFT.comp_hom]
  infer_instance

variable (P : FinitePatch J)

/-- Restrict the local orbit equations using the full inverse image of
an open on the quotient. The base of the original atlas is arbitrary. -/
private theorem inverseImage_orbit {B Y : SchFT ℂ} (j : B ⟶ P.O) [Mono j.hom]
    (u : Y ⟶ P.T) (f : Y ⟶ B) (e : u ≫ P.g = f ≫ j)
    (hr : range u.hom = P.g.hom ⁻¹' range j.hom) : LocalOrbit J (u ≫ P.v) f := by
  refine ⟨?_, ?_, ?_⟩
  · have he : range (u ≫ P.v).hom = P.v.hom '' (P.g.hom ⁻¹' range j.hom) := by
      rw [← hr]
      exact Set.range_comp P.v.hom u.hom
    intro r
    rw [he]
    exact P.orbit.saturated _ r
  · intro Z r x y hx hy
    have h := P.orbit.inv r (x ≫ u.hom) (y ≫ u.hom)
      (by rw [Category.assoc]; exact hx) (by rw [Category.assoc]; exact hy)
    have eq : u.hom ≫ P.g.hom = f.hom ≫ j.hom := congrArg (fun k ↦ k.hom) e
    apply (cancel_mono j.hom).mp
    rwa [Category.assoc, Category.assoc, eq, ← Category.assoc, ← Category.assoc] at h
  · intro x y hxy
    have he : P.g.pt (u.pt x) = P.g.pt (u.pt y) := by
      rw [← SFT.pt_comp, ← SFT.pt_comp, e, SFT.pt_comp, SFT.pt_comp, hxy]
    rw [SFT.pt_comp, SFT.pt_comp]
    exact P.orbit.orbit _ _ he

/-- Restrict to exactly the specified nonempty affine open, with its full
scheme-theoretic inverse image upstairs. -/
def restrict (B : P.O.X.Opens) (ha : IsAffineOpen B) (hn : (B : Set P.O.X).Nonempty) :
    P.Shrink := by
  let U := P.g.hom ⁻¹ᵁ B
  have : IsAffine B.toScheme := ha
  have : IsAffine U.toScheme := ha.preimage P.g.hom
  have : IsSFT (B.ι ≫ P.O.π) := by constructor
  have : IsSFT (U.ι ≫ P.T.π) := by constructor
  let O : SchFT ℂ := ⟨_, B.ι ≫ P.O.π⟩
  let T : SchFT ℂ := ⟨_, U.ι ≫ P.T.π⟩
  let j : O ⟶ P.O := ⟨B.ι, rfl⟩
  let u : T ⟶ P.T := ⟨U.ι, rfl⟩
  have pb := (isPullback_morphismRestrict P.g.hom B).flip
  let g : T ⟶ O := ⟨P.g.hom ∣_ B, by
    change (P.g.hom ∣_ B) ≫ B.ι ≫ P.O.π = U.ι ≫ P.T.π
    rw [← Category.assoc, ← pb.w, Category.assoc, P.g.over]⟩
  have sq : IsPullback u.hom g.hom P.g.hom j.hom := pb
  have hj : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion B.ι)
  have hu : IsOpenImmersion u.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have : Nonempty O.X := ⟨⟨_,hn.choose_spec⟩⟩
  have : IrreducibleSpace O.X := j.hom.isOpenEmbedding.irreducibleSpace
  have : IsAffine O.X := ha
  have : IsAffine T.X := ha.preimage P.g.hom
  have : Smooth O.π := by rw [← j.over]; infer_instance
  have : Smooth T.π := by rw [← u.over]; infer_instance
  have : IsQuasiProjective O.π := IsQuasiProjective.of_affine O.π
  have : Surjective g.hom := MorphismProperty.of_isPullback (P := @Surjective) sq P.onto
  have : Etale g.hom := MorphismProperty.of_isPullback (P := @Etale) sq P.et
  have : IsFinite g.hom := MorphismProperty.of_isPullback (P := @IsFinite) sq P.fin
  have : Nonempty T.X := g.hom.surjective.nonempty
  have : IsOpenImmersion (u ≫ P.v).hom := inferInstanceAs (IsOpenImmersion (u.hom ≫ P.v.hom))
  have hd : DenseRange j.hom := by
    rw [DenseRange, show range j.hom = (B : Set P.O.X) from B.range_ι]
    exact B.isOpen.dense hn
  have hr : range u.hom = P.g.hom ⁻¹' range j.hom := by
    rw [show range j.hom = (B : Set P.O.X) from B.range_ι]
    exact U.range_ι
  have du : DenseRange u.hom := by
    rw [DenseRange, hr]
    exact Dense.preimage hd P.g.hom.isOpenMap
  have dv : DenseRange (u ≫ P.v).hom := P.dense.comp du P.v.hom.continuous
  have orb := P.inverseImage_orbit j u g (SFT.Hom.ext sq.w) hr
  have pos := coarse_positive_dimension j (𝟙 O) hd P.pos
  exact ⟨⟨O,T,u ≫ P.v,g,orb,dv,pos⟩,j,u,hd,du,sq,rfl⟩

theorem restrict_range (B : P.O.X.Opens) (ha : IsAffineOpen B) (hn : (B : Set P.O.X).Nonempty) :
    range (P.restrict B ha hn).j.hom = (B : Set P.O.X) := B.range_ι

/-- Keep finitely many specified fibres. Neither open needs to be dense
if it already contains the indicated points or their complete fibres. -/
theorem exists_shrink_of_finite (B : P.O.X.Opens) (U : P.T.X.Opens)
    {F : Set P.O.X} (hf : F.Finite) (hne : F.Nonempty)
    (hb : F ⊆ (B : Set P.O.X)) (hu : P.g.hom ⁻¹' F ⊆ (U : Set P.T.X)) :
    ∃ K : P.Shrink, F ⊆ range K.j.hom ∧ range K.j.hom ⊆ (B : Set P.O.X) ∧
      range K.u.hom ⊆ (U : Set P.T.X) ∧
      ∃ b : Γ(P.O.X, ⊤), range K.j.hom = (P.O.X.basicOpen b : Set P.O.X) := by
  let C : P.O.X.Opens := ⟨(P.g.hom '' (U : Set P.T.X)ᶜ)ᶜ,
    (P.g.hom.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hsub : F ⊆ ((B ⊓ C : P.O.X.Opens) : Set P.O.X) := by
    intro y hy
    refine ⟨hb hy, ?_⟩
    rintro ⟨x,hx,rfl⟩
    exact hx (hu hy)
  obtain ⟨b,hb',hf'⟩ := FiniteShrink.exists_basicOpen_of_finite hf hsub
  let K := P.restrict (P.O.X.basicOpen b) ((isAffineOpen_top _).basicOpen b) (hne.mono hf')
  have hr : range K.j.hom = (P.O.X.basicOpen b : Set P.O.X) := P.restrict_range ..
  refine ⟨K, by rwa [hr], ?_, ?_, b, hr⟩
  · rw [hr]
    exact fun _ h ↦ (hb' h).1
  · rw [K.range_chart, hr]
    intro x hx
    by_contra h
    exact (hb' (show P.g.hom x ∈ P.O.X.basicOpen b from hx)).2 ⟨x,h,rfl⟩

/-- Simultaneous principal refinement inside a nonempty open of the quotient
and an arbitrary dense open of the chart. The chart may be reducible. -/
theorem exists_shrink (B : P.O.X.Opens) (hb : (B : Set P.O.X).Nonempty)
    (U : P.T.X.Opens) (hu : Dense (U : Set P.T.X)) :
    ∃ K : P.Shrink, range K.j.hom ⊆ (B : Set P.O.X) ∧
      range K.u.hom ⊆ (U : Set P.T.X) ∧
      ∃ b : Γ(P.O.X, ⊤), range K.j.hom = (P.O.X.basicOpen b : Set P.O.X) := by
  have : IsDominant U.ι := by rw [isDominant_iff, DenseRange, U.range_ι]; exact hu
  have : NoetherianSpace P.T.X := by
    have := LocallyOfFiniteType.isLocallyNoetherian P.T.π
    have := QuasiCompact.compactSpace_of_compactSpace P.T.π
    have : AlgebraicGeometry.IsNoetherian P.T.X := by constructor
    infer_instance
  have : LocallyQuasiFinite P.g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified P.g.hom
  have hU := coarse_generic_fibre_subset P.g.hom U (P.g.hom.isDiscrete_preimage_singleton _)
  obtain ⟨y,hy⟩ := hb
  have hg : genericPoint P.O.X ∈ B := (genericPoint_specializes y).mem_open B.isOpen hy
  obtain ⟨K,_,h1,h2,h3⟩ := P.exists_shrink_of_finite B U
    (finite_singleton (genericPoint P.O.X)) (singleton_nonempty _) (singleton_subset_iff.mpr hg) hU
  exact ⟨K,h1,h2,h3⟩

/-- The ambient atlas open need not be saturated. -/
theorem exists_shrink_in (B : P.O.X.Opens) (hb : (B : Set P.O.X).Nonempty)
    (V : R.U.Opens) (hd : Dense (V : Set R.U)) :
    ∃ K : P.Shrink, range K.j.hom ⊆ (B : Set P.O.X) ∧
      range K.patch.v.hom ⊆ (V : Set R.U) ∧
      ∃ b : Γ(P.O.X, ⊤), range K.j.hom = (P.O.X.basicOpen b : Set P.O.X) := by
  obtain ⟨K,h1,h2,h3⟩ := P.exists_shrink B hb (P.v.hom ⁻¹ᵁ V) (hd.preimage P.v.hom.isOpenMap)
  refine ⟨K,h1,?_,h3⟩
  rw [K.v_eq]
  rintro _ ⟨x,rfl⟩
  exact h2 (mem_range_self x)

#print axioms Shrink.comm
#print axioms Shrink.mem_iff
#print axioms Shrink.same_fibre
#print axioms exists_shrink_of_finite
#print axioms exists_shrink
#print axioms exists_shrink_in
#print axioms Shrink.range_chart
#print axioms Shrink.immersion
#print axioms restrict
#print axioms restrict_range
end FinitePatch
end Positive.Active
end
