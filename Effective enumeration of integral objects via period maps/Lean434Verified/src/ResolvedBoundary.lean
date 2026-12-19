import MixedSections
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main

/-! # Section 4.3. Resolution of the covering space over a compactified open

A finite étale cover of the smooth open determines an actual projective model.
The scheme over the interior is *exactly* the original cover. Indeed, the
induced map into the open pullback has closed image by properness over the
interior, and dense image by the density of the given open immersion.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Resolved
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

section Range
variable {A V Z Y : Scheme.{0}}

/-- Properness of the map over the interior rules out extra points of the
compactification above that interior. No normality assumption is needed. -/
theorem proper_range (w : A ⟶ Z) (ρ : A ⟶ V) (j : V ⟶ Y) (μ : Z ⟶ Y)
    [IsOpenImmersion j] [IsProper ρ] [IsSeparated μ] (hd : DenseRange w)
    (h : w ≫ μ = ρ ≫ j) : μ ⁻¹' Set.range j = Set.range w := by
  let i := pullback.fst μ j
  let e := pullback.lift w ρ h
  have hleft : e ≫ i = w := pullback.lift_fst ..
  have : IsProper (e ≫ pullback.snd μ j) := by
    rw [show e ≫ pullback.snd μ j = ρ from pullback.lift_snd ..]
    infer_instance
  have : IsProper e := IsProper.of_comp e (pullback.snd μ j)
  have he : i '' Set.range e = Set.range w := by
    rw [← Set.range_comp, ← hleft]
    rfl
  have hsur : Set.range e = Set.univ := by
    rw [← e.isClosedMap.isClosed_range.closure_eq,
      i.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, he,
      hd.closure_range, Set.preimage_univ]
  rw [← he, hsur, Set.image_univ]
  exact (IsOpenImmersion.range_pullbackFst j μ).symm

/-- A proper cover continues to give a cartesian square in any separated
extension with a dense open copy of its total space. -/
theorem proper_square (w : A ⟶ Z) (ρ : A ⟶ V) (j : V ⟶ Y) (μ : Z ⟶ Y)
    [IsOpenImmersion w] [IsOpenImmersion j] [IsProper ρ] [IsSeparated μ]
    (hd : DenseRange w) (h : w ≫ μ = ρ ≫ j) : IsPullback ρ w j μ := by
  apply IsOpenImmersion.isPullback ρ w j μ h
  exact SetLike.coe_injective (proper_range w ρ j μ hd h)
end Range

section Models
variable {A : Scheme.{0}} {u : A ⟶ Sp ℂ} (M : Resolution.Model u)

theorem model_snc : SNC M.π (Set.range M.j)ᶜ := by
  refine ⟨Fin M.n,M.V,M.snc,fun x => ?_⟩
  rw [Set.mem_compl_iff, M.range]
  simp only [not_forall, not_not]

theorem model_integral [IrreducibleSpace A] : IsIntegral M.Y := by
  have hc : IsIrreducible (Set.univ : Set A) := (irreducibleSpace_def A).mp inferInstance
  have hr := hc.image M.j M.j.continuous.continuousOn
  rw [Set.image_univ] at hr
  have hir := hr.closure
  rw [M.dense.closure_range] at hir
  have : IrreducibleSpace M.Y := (irreducibleSpace_def M.Y).mpr hir
  have := Smooth.isReduced M.π
  exact isIntegral_of_irreducibleSpace_of_isReduced M.Y

theorem model_positive (hd : 0 < topologicalKrullDim A) : 0 < topologicalKrullDim M.Y :=
  hd.trans_le M.j.isOpenEmbedding.isInducing.topologicalKrullDim_le

theorem model_sft : IsSFT M.π where
  toIsSeparated := IsQuasiProjective.isSeparated M.π
  toQuasiCompact := M.quasiProjective.quasiCompact
  toLocallyOfFiniteType := IsQuasiProjective.locallyOfFiniteType M.π
end Models

/-- The smooth projective pair in the first sentence of §4.3. -/
theorem base_pair (V : SchFT ℂ) [IrreducibleSpace V.X] [Smooth V.π]
    [IsQuasiProjective V.π] :
    ∃ (Y : SchFT ℂ) (j : V ⟶ Y), IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
      Smooth Y.π ∧ IsProjective Y.π ∧ IsIntegral Y.X ∧ SNC Y.π (Set.range j.hom)ᶜ := by
  let : Resolution := Resolution.assemblyStep
  obtain ⟨M,hp⟩ := Resolution.compactify V.π inferInstance
  have := model_sft M
  let Y : SchFT ℂ := ⟨M.Y,M.π⟩
  exact ⟨Y,⟨M.j,M.over⟩,M.openImm,M.dense,inferInstanceAs (Smooth M.π),hp,
    model_integral M,model_snc M⟩

section Relative
variable {A V Y : SchFT ℂ} (ρ : A ⟶ V) (j : V ⟶ Y)

/-- The relative dimension has no contribution from the étale morphism. -/
theorem etale_dim [Etale ρ.hom] [Smooth V.π] [IsIntegral V.X] [IrreducibleSpace A.X] :
    topologicalKrullDim A.X = topologicalKrullDim V.X := by
  have hs : Smooth A.π := by rw [← ρ.over]; infer_instance
  have := Smooth.isReduced A.π
  have := isIntegral_of_irreducibleSpace_of_isReduced A.X
  let x : A.X := Classical.ofNonempty
  rw [← A.π.rdim_eq_dim x, ← V.π.rdim_eq_dim (ρ.hom x), ← ρ.over,
    Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]

/-- Compactify the total space relative to the projective base by resolving
an immersion into a product with a projective space. -/
theorem relative_pair [IsQuasiProjective A.π] [Smooth A.π] [IrreducibleSpace A.X]
    [IsProjective Y.π] (g : A ⟶ Y) :
    ∃ (Z : SchFT ℂ) (w : A ⟶ Z) (μ : Z ⟶ Y), w ≫ μ = g ∧
      IsOpenImmersion w.hom ∧ DenseRange w.hom ∧ IsIntegral Z.X ∧
      Smooth Z.π ∧ IsProjective Z.π ∧ IsProjective μ.hom ∧ SNC Z.π (Set.range w.hom)ᶜ := by
  let : Resolution := Resolution.assemblyStep
  have : IsQuasiProjective (g.hom ≫ Y.π) := by rw [g.over]; infer_instance
  have hg := IsQuasiProjective.of_comp g.hom Y.π
  obtain ⟨ι,hi,e,he⟩ := hg.embedding
  let a := prod.lift g.hom e
  let b : Y.X ⨯ PSpace ι ⟶ Y.X := prod.fst
  have hp : IsProjective (b ≫ Y.π) := IsProjective.comp b Y.π
  have := IsProjective.isQuasiProjective (b ≫ Y.π)
  have eq : a ≫ b = g.hom := prod.lift_fst ..
  have heq : a ≫ b ≫ Y.π = A.π := by rw [← Category.assoc, eq, g.over]
  have hs : Smooth (a ≫ b ≫ Y.π) := by rw [heq]; infer_instance
  obtain ⟨M,p,hp'⟩ := Resolution.resolve a (b ≫ Y.π) hs
  have := model_sft M
  have := hp'.projective
  let Z : SchFT ℂ := ⟨M.Y,M.π⟩
  let w : A ⟶ Z := ⟨M.j,M.over.trans heq⟩
  let μ : Z ⟶ Y := ⟨p ≫ b, by rw [Category.assoc]; exact hp'.over⟩
  refine ⟨Z,w,μ,?_,M.openImm,M.dense,model_integral M,inferInstanceAs (Smooth M.π),
    hp'.projective_comp hp,IsProjective.comp p b,model_snc M⟩
  apply SFT.Hom.ext
  change M.j ≫ p ≫ b = g.hom
  rw [← Category.assoc,hp'.comm,eq]

/-- Smooth projective model of the finite étale cover, with control of the
entire inverse image of the base boundary. -/
theorem covering_pair [IsFinite ρ.hom] [Etale ρ.hom] [IsOpenImmersion j.hom]
    [IsProjective Y.π] [Smooth Y.π] [IsIntegral Y.X] [IrreducibleSpace A.X] :
    ∃ (Z : SchFT ℂ) (w : A ⟶ Z) (μ : Z ⟶ Y), w ≫ μ = ρ ≫ j ∧
      IsOpenImmersion w.hom ∧ DenseRange w.hom ∧ IsIntegral Z.X ∧
      Smooth Z.π ∧ IsProjective Z.π ∧ IsProjective μ.hom ∧
      IsPullback ρ.hom w.hom j.hom μ.hom ∧
      μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range w.hom)ᶜ ∧
      SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' (Set.range j.hom)ᶜ) ∧
      topologicalKrullDim Z.X = topologicalKrullDim Y.X ∧
      (∃ x, μ.hom.EtaleAt x) := by
  have hs : Smooth V.π := by rw [← j.over]; infer_instance
  have : Smooth A.π := by rw [← ρ.over]; infer_instance
  have := IsProjective.isQuasiProjective Y.π
  have : IsQuasiProjective A.π := by
    have : IsQuasiProjective j.hom := IsQuasiProjective.of_isImmersion j.hom
    have : IsQuasiProjective V.π := by rw [← j.over]; infer_instance
    obtain ⟨H,hH⟩ := IsQuasiProjective.exists_isAmple V.π
    exact (hH.pull_affine ρ.hom).isQuasiProjective A.π
  obtain ⟨Z,w,μ,eq,hw,hd,hz,hsm,hp,hμ,hb⟩ := relative_pair (ρ ≫ j)
  have := IsProjective.isProper μ.hom
  have hc : w.hom ≫ μ.hom = ρ.hom ≫ j.hom := congrArg SFT.Hom.hom eq
  have hr := proper_range w.hom ρ.hom j.hom μ.hom hd hc
  have hs' : μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range w.hom)ᶜ := by
    rw [Set.preimage_compl,hr]
  refine ⟨Z,w,μ,eq,hw,hd,hz,hsm,hp,hμ,proper_square w.hom ρ.hom j.hom μ.hom hd hc,
    hs',?_,?_,?_⟩
  · rw [μ.over,hs']; exact hb
  · rw [← etale_dim w]
    have : Etale (ρ ≫ j).hom := by change Etale (ρ.hom ≫ j.hom); infer_instance
    exact etale_dim (ρ ≫ j)
  · exact etale_point_of_common_open (𝟙 A) w ρ j μ (by rw [Category.id_comp,eq])
end Relative

#print axioms proper_range
#print axioms proper_square
#print axioms base_pair
#print axioms relative_pair
#print axioms covering_pair
end
end Positive.Resolved
