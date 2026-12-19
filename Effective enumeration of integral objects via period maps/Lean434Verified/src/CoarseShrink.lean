import ComponentCoarse

/-! # A smooth affine coarse window for a component atlas

The bad image need not be closed. We avoid its closure by working over the
coarse generic point, without any irreducibility assumption on the atlas.
-/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active

section Generic
variable {X Y : Scheme.{0}} [NoetherianSpace X] [IrreducibleSpace Y]

/-- Over the generic point of the target, passing to the closure of the
image of a closed set introduces no new points. -/
theorem coarse_generic_mem_image (c : X ⟶ Y) {F : Set X} (hc : IsClosed F)
    (h : genericPoint Y ∈ closure (c '' F)) : genericPoint Y ∈ c '' F := by
  obtain ⟨S, hf, hs, hi, hS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [hS, sUnion_eq_biUnion] at h
  simp only [image_iUnion] at h
  rw [hf.closure_biUnion] at h
  obtain ⟨A, hA, hη⟩ := mem_iUnion₂.mp h
  have ha := (hi A hA).isGenericPoint_genericPoint (hs A hA)
  refine ⟨_, (show A ⊆ F by rw [hS]; exact subset_sUnion_of_mem hA) ha.mem, ?_⟩
  exact (((ha.image c.continuous).specializes hη).antisymm (genericPoint_specializes _)).eq

/-- A discrete generic fibre lies in every dense open of a Noetherian source. -/
theorem coarse_generic_fibre_subset (c : X ⟶ Y) (V : X.Opens) [IsDominant V.ι]
    (hd : _root_.IsDiscrete (c ⁻¹' {genericPoint Y})) : c ⁻¹' {genericPoint Y} ⊆ (V : Set X) := by
  intro x hx
  have hV : Dense (V : Set X) := V.range_ι ▸ (show Dense (range V.ι) from V.ι.denseRange)
  have hC := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨W, ho, hn, hw⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hC
  obtain ⟨z, hz, hzV⟩ := hV.inter_open_nonempty W ho hn
  have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
  have hsp := hg.specializes (show x ∈ irreducibleComponent x from mem_irreducibleComponent)
  have hm := hsp.map c.continuous
  change c x = genericPoint Y at hx
  rw [hx] at hm
  have he := hd.eq_of_specializes hsp (hm.antisymm (genericPoint_specializes _)).eq hx
  rw [← he]
  exact (hg.specializes (hw hz)).mem_open V.isOpen hzV

/-- The closure of the bad image still misses the coarse generic point. -/
theorem coarse_generic_avoid (c : X ⟶ Y) [LocallyQuasiFinite c]
    (V : X.Opens) [IsDominant V.ι] : genericPoint Y ∉ closure (c '' (V : Set X)ᶜ) := by
  intro h
  obtain ⟨x, hx, he⟩ := coarse_generic_mem_image c V.isOpen.isClosed_compl h
  exact hx (coarse_generic_fibre_subset c V (c.isDiscrete_preimage_singleton _) he)
end Generic

variable {Z : SchFT ℂ}

/-- Choose a smooth affine dense open inside any neighbourhood of the generic point. -/
theorem coarse_affine_neighbourhood [IsIntegral Z.X] (B : Z.X.Opens)
    (hb : genericPoint Z.X ∈ B) :
    ∃ (O : SchFT ℂ) (j : O ⟶ Z), IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
      IrreducibleSpace O.X ∧ IsAffine O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
      range j.hom ⊆ (B : Set Z.X) := by
  have : LocallyOfFinitePresentation Z.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨z,hz⟩ := Z.π.dense_smoothLocus_of_perfectField.nonempty
  have hs := (genericPoint_specializes z).mem_open Z.π.smoothLocus.isOpen hz
  obtain ⟨A,ha,hη,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Z.X ∈ B ⊓ Z.π.smoothLocus from ⟨hb, hs⟩)
  have : IsSFT (A.ι ≫ Z.π) := by constructor
  let O : SchFT ℂ := ⟨_, A.ι ≫ Z.π⟩
  let j : O ⟶ Z := ⟨A.ι, rfl⟩
  have hf : IsAffine O.X := ha
  have hr : range j.hom = (A : Set Z.X) := A.range_ι
  refine ⟨O, j, inferInstanceAs (IsOpenImmersion A.ι), ?_, ?_, hf, ?_,
    IsQuasiProjective.of_affine O.π, ?_⟩
  · rw [isDominant_iff, DenseRange, hr]
    exact A.isOpen.dense ⟨_,hη⟩
  · have hn : Nonempty A := ⟨⟨_, hη⟩⟩
    change IrreducibleSpace A
    infer_instance
  · change Smooth (A.ι ≫ Z.π)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ (hsub x.property).2
  · rw [hr]
    exact fun _ hx ↦ (hsub hx).1

private theorem coarse_shrink_aux {X : Scheme.{0}} [NoetherianSpace X] [IsIntegral Z.X]
    (c : X ⟶ Z.X)
    (V : X.Opens) [Etale (V.ι ≫ c)]
    (hb : genericPoint Z.X ∈ range (V.ι ≫ c))
    (hfib : c ⁻¹' {genericPoint Z.X} ⊆ (V : Set X)) :
    ∃ (O : SchFT ℂ) (j : O ⟶ Z), IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
      IrreducibleSpace O.X ∧ IsAffine O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
      range j.hom ⊆ range c ∧ Disjoint (range j.hom) (c '' (V : Set X)ᶜ) := by
  let B : Z.X.Opens := ⟨range (V.ι ≫ c), (V.ι ≫ c).isOpenMap.isOpen_range⟩
  let G : Z.X.Opens := ⟨(closure (c '' (V : Set X)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩
  have avoid : genericPoint Z.X ∉ closure (c '' (V : Set X)ᶜ) := by
    intro h
    obtain ⟨x,hx,he⟩ := coarse_generic_mem_image c V.isOpen.isClosed_compl h
    exact hx (hfib he)
  obtain ⟨O,j,hj,hd,hi,hf,hs,hq,hr⟩ := coarse_affine_neighbourhood (Z := Z) (B ⊓ G)
    ⟨hb,avoid⟩
  refine ⟨O,j,hj,hd,hi,hf,hs,hq,?_,disjoint_left.mpr fun _ hx hy ↦ (hr hx).2 (subset_closure hy)⟩
  intro x hx
  obtain ⟨y,hy⟩ := (hr hx).1
  exact ⟨V.ι y,hy⟩

/-- Shrink a dominant locally quasi-finite map along its dense étale open.
The result supplies exactly the two range conditions of `component_coarse`. -/
theorem coarse_shrink {X : Scheme.{0}} [NoetherianSpace X] [IsIntegral Z.X]
    (c : X ⟶ Z.X) [IsDominant c] [LocallyQuasiFinite c]
    (V : X.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c)] :
    ∃ (O : SchFT ℂ) (j : O ⟶ Z), IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
      IrreducibleSpace O.X ∧ IsAffine O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
      range j.hom ⊆ range c ∧ Disjoint (range j.hom) (c '' (V : Set X)ᶜ) := by
  obtain ⟨z,hz⟩ := (show Dense (range (V.ι ≫ c)) from (V.ι ≫ c).denseRange).nonempty
  exact coarse_shrink_aux (Z := Z) c V
    ((genericPoint_specializes z).mem_open (V.ι ≫ c).isOpenMap.isOpen_range hz)
    (coarse_generic_fibre_subset c V (c.isDiscrete_preimage_singleton _))

private theorem coarse_noetherian (A : SchFT ℂ) : NoetherianSpace A.X := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.π
  have := QuasiCompact.compactSpace_of_compactSpace A.π
  have : AlgebraicGeometry.IsNoetherian A.X := by constructor
  infer_instance

variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'}

/-- Arrows out of the étale locus have discrete generic fibre. Their targets
therefore lie in every dense open pulled back by the étale target map. -/
theorem coarse_generic_of_orbits (J : ComplexAtlas R) [IsIntegral Z.X]
    (c : J.obj ⟶ Z) (V : R.U.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c.hom)]
    (hover : R.s ≫ c.hom = R.t ≫ c.hom)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ V → x ≫ c.hom = y ≫ c.hom →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y)
    (x : V.toScheme) (hx : c.hom (V.ι x) = genericPoint Z.X) :
    c.hom ⁻¹' {genericPoint Z.X} ⊆ (V : Set R.U) := by
  intro y hy
  change c.hom y = genericPoint Z.X at hy
  obtain ⟨z,hzx,hzy⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := c.hom) (g := c.hom) (V.ι x) y (hx.trans hy.symm)
  obtain ⟨r,hr⟩ := coarse_range_of_geometric V.ι c.hom hover
    (fun L _ _ a b ha ↦ geo L a b (by rwa [V.range_ι] at ha)) z ⟨x,hzx.symm⟩
  have hrs : R.s r = V.ι x := by
    rw [← pullback.lift_fst R.s R.t hover, Scheme.Hom.comp_apply, hr, hzx]
  have hrt : R.t r = y := by
    rw [← pullback.lift_snd R.s R.t hover, Scheme.Hom.comp_apply, hr, hzy]
  obtain ⟨w,hw,hw'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := R.s) (g := V.ι) r x hrs
  let q := pullback.snd R.s V.ι ≫ V.ι ≫ c.hom
  let t := pullback.fst R.s V.ι ≫ R.t
  have : NoetherianSpace R.R := coarse_noetherian J.arr
  have : NoetherianSpace (pullback R.s V.ι : Scheme.{0}) :=
    (pullback.fst R.s V.ι).isOpenEmbedding.isInducing.noetherianSpace
  have : IsDominant (t ⁻¹ᵁ V).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    have hd : Dense (V : Set R.U) := V.range_ι ▸ (show Dense (range V.ι) from V.ι.denseRange)
    exact hd.preimage t.isOpenMap
  have : LocallyQuasiFinite q :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified q
  have he : q w = genericPoint Z.X := by
    unfold q
    rw [Scheme.Hom.comp_apply, hw']
    exact hx
  have hm : t w ∈ V := coarse_generic_fibre_subset q (t ⁻¹ᵁ V)
    (q.isDiscrete_preimage_singleton _) he
  unfold t at hm
  rwa [Scheme.Hom.comp_apply, hw, hrt] at hm

/-- Geometric orbits and étaleness on the dense good open suffice even
without dominance or quasi-finiteness hypotheses on the full coarse map. -/
theorem coarse_shrink_of_orbits (J : ComplexAtlas R) [IsIntegral Z.X]
    (c : J.obj ⟶ Z) (V : R.U.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c.hom)]
    (hne : Nonempty R.U) (hover : R.s ≫ c.hom = R.t ≫ c.hom)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ V → x ≫ c.hom = y ≫ c.hom →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y) :
    ∃ (O : SchFT ℂ) (j : O ⟶ Z), IsOpenImmersion j.hom ∧ IsDominant j.hom ∧
      IrreducibleSpace O.X ∧ IsAffine O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
      range j.hom ⊆ range c.hom ∧ Disjoint (range j.hom) (c.hom '' (V : Set R.U)ᶜ) := by
  have : NoetherianSpace R.U := coarse_noetherian J.obj
  obtain ⟨v⟩ := V.ι.denseRange.nonempty
  have hb : genericPoint Z.X ∈ range (V.ι ≫ c.hom) :=
    (genericPoint_specializes ((V.ι ≫ c.hom) v)).mem_open (V.ι ≫ c.hom).isOpenMap.isOpen_range
      (mem_range_self v)
  obtain ⟨x,hx⟩ := hb
  exact coarse_shrink_aux (Z := Z) c.hom V ⟨x,hx⟩
    (coarse_generic_of_orbits J c V hover geo x hx)

#print axioms coarse_shrink
#print axioms coarse_shrink_of_orbits
end Positive.Active
end
