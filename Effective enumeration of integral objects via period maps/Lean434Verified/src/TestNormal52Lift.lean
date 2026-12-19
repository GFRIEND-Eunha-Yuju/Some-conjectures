import TestNormal51Open

/-! # Lifting one old sheet to a normal modification

The only comparison map points to the old (not necessarily equivariant)
model. Over the isomorphism open its restriction is forced. Normality of
*the given modification* takes the place of a relative normalization used
in constructing a separate equivariant comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal52
open Strict46 Strict49 Normal51
variable {X M Y V W : Scheme.{0}} {O : X.Opens} {r : M ⟶ X} [IsIso (r ∣_ O)]
  {p : Y ⟶ X} {j : O.toScheme ⟶ Y} {m : M ⟶ Y}

/-- No commutation condition on the two inverse sections is needed. -/
theorem over_open (hp : IsPullback j (𝟙 _) p O.ι) (hm : m ≫ p = r) :
    sectionOver r O ≫ m = j := by
  apply unique_over_open hp (i := 𝟙 _)
  · rw [Category.assoc,hm]; exact (sectionOver_cartesian r O).w
  · exact hp.w

/-- Lift an old open, over the prescribed inverse of `r`. The open may be
smaller than the full preimage of `O`; dominance is only on the old sheets
retained in `V`. The old total space, not the modification, is smooth. -/
theorem lift_dense [AlgebraicGeometry.IsNoetherian M] (hn : nnNormal M)
    (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M))
    (hp : IsPullback j (𝟙 _) p O.ι) (hm : m ≫ p = r)
    (e : V ⟶ Y) [IsFinite e] [Etale e] (σ : V ⟶ Sp ℂ) [Smooth σ] [QuasiCompact σ]
    (d : W ⟶ V) [IsOpenImmersion d] [IsDominant d] (w : W ⟶ O.toScheme)
    (eq : d ≫ e = w ≫ j) :
    ∃ l : W ⟶ pullback e m, IsOpenImmersion l ∧ IsDominant l ∧ IntegralLLP l ∧
      l ≫ pullback.fst e m = d ∧ l ≫ pullback.snd e m = w ≫ sectionOver r O := by
  let t := sectionOver r O
  have : IsDominant t := by
    constructor
    rw [DenseRange,IsolatedCentre.range_section]
    exact hd
  have : IsOpenImmersion t := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (sectionOver_cartesian r O).flip inferInstance
  have ll := normal_open_llp hn t
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hp.flip inferInstance
  let a := pullback.fst e j
  let u := pullback.snd e j
  let i := pullback.lift d w eq
  have ia : i ≫ a = d := pullback.lift_fst ..
  have : IsOpenImmersion (i ≫ a) := ia.symm ▸ inferInstanceAs (IsOpenImmersion d)
  have : IsDominant (i ≫ a) := ia.symm ▸ inferInstanceAs (IsDominant d)
  have := IsOpenImmersion.of_comp i a
  have := IsDominant.of_comp_of_isOpenImmersion i a
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have : AlgebraicGeometry.IsNoetherian V := {}
  have := a.isOpenEmbedding.isInducing.noetherianSpace
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ σ)
  have : AlgebraicGeometry.IsNoetherian (pullback e j) := {}
  have li := normal_open_llp (nnNormal_of_open a
    (fun x ↦ ⟨(σ.smoothAt x).isDomain,normal_of_smooth σ x⟩)) i
  let q := pullback.snd e m
  have tj : t ≫ m = j := over_open hp hm
  let k := pullback.lift a (u ≫ t) (by
    rw [Category.assoc,tj]; exact pullback.condition : a ≫ e = (u ≫ t) ≫ m)
  have ka : k ≫ pullback.fst e m = a := pullback.lift_fst ..
  have sq : IsPullback k u q t := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback e m)
    rw [ka,tj]; exact IsPullback.of_hasPullback e j
  have : IsOpenImmersion k := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have : IsDominant k := isDominant_fst_of_isPullback_open sq q.isOpenMap
  refine ⟨i ≫ k,by infer_instance,by infer_instance,li.comp (ll.base_change sq.flip),?_,?_⟩
  · rw [Category.assoc,ka,ia]
  · change (i ≫ k) ≫ q = _
    rw [Category.assoc,sq.w,← Category.assoc,show i ≫ u = w from pullback.lift_snd ..]
end Positive.TheoremSix.Isolated.Normal52
