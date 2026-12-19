import TestStrict46Graph
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open Frame44
open Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section General
variable {X Y Z W : Scheme.{0}}

/-- Base change along an open map preserves both dense opens. -/
theorem birat_change {p : X ⟶ Y} {g : Z ⟶ Y} {r : W ⟶ X} {k : W ⟶ Z}
    (sq : IsPullback r k p g) (hp : Birat p) (hg : IsOpenMap g) (hr : IsOpenMap r) : Birat k := by
  obtain ⟨T,i,hi,hd,ho,hj⟩ := hp
  let b := IsPullback.of_hasPullback r i
  let c := b.paste_horiz sq.flip
  exact ⟨_,pullback.fst r i, inferInstance, isDominant_fst_of_isPullback_open b hr,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) c.flip inferInstance,
    isDominant_fst_of_isPullback_open c hg⟩

/-- An open arrow whose target lands in the smooth comparison open has
exactly one lift to the target base change, on arbitrary test schemes. -/
theorem unique_over_open {U : Z.Opens} {q : X ⟶ Z} {j : U.toScheme ⟶ X}
    (sq : IsPullback j (𝟙 _) q U.ι) {x y : W ⟶ X} {i : W ⟶ U.toScheme}
    (e : x ≫ q = i ≫ U.ι) (f : y ≫ q = i ≫ U.ι) : x = y := by
  have hx := sq.lift_snd x i e
  have hy := sq.lift_snd y i f
  rw [Category.comp_id] at hx hy
  exact (sq.lift_fst x i e).symm.trans ((congrArg (· ≫ j) (hx.trans hy.symm)).trans (sq.lift_fst y i f))
end General

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)

abbrev comparison := pullback.lift E.d E.v E.right.symm

theorem comparison_proper : IsProper (comparison E) := by
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := E.resolves.projective
  have : IsProper (comparison E ≫ pullback.fst B.t A.q) := by
    rw [pullback.lift_fst]; exact IsProjective.isProper E.d
  exact IsProper.of_comp (comparison E) (pullback.fst B.t A.q)

theorem comparison_dom : IsDominant (comparison E) := by
  let u := pullback.lift E.v E.d E.right
  have du : IsDominant u := by
    have := IsQuasiProjective.locallyOfFiniteType A.N.π
    have d := (pullback.fst A.q B.t ≫ A.N.π).denseRange_anSupport s₀
    constructor
    apply d.mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := E.change_surjective E.right E.wv I.compat.symm x
    exact ⟨z.val.support,(Scheme.pt.support_pt u z.val).symm⟩
  let b := pullbackSymmetry A.q B.t
  have eq : comparison E = u ≫ b.hom := by
    apply pullback.hom_ext <;> simp [comparison,u,b]
  rw [eq]; infer_instance

theorem comparison_square : IsPullback (E.T.j ≫ comparison E) (𝟙 _) (pullback.fst B.t A.q) A.arrowOpen.ι := by
  have ej : (E.T.j ≫ comparison E) ≫ pullback.fst B.t A.q = A.arrowOpen.ι := by
    rw [Category.assoc,pullback.lift_fst,E.resolves.comm]
  have sub : range (A.arrowOpen.ι ≫ B.t) ⊆ range A.U.ι := by
    rw [A.U.range_ι]
    rintro _ ⟨z,rfl⟩
    exact z.property.2
  let t := IsOpenImmersion.lift A.U.ι (A.arrowOpen.ι ≫ B.t) sub
  have ht : t ≫ A.U.ι = A.arrowOpen.ι ≫ B.t := IsOpenImmersion.lift_fac ..
  refine IsPullback.mk' (by rw [ej,Category.id_comp]) ?_ ?_
  · intro W a b _ h
    simpa only [Category.comp_id] using h
  · intro W a b h
    refine ⟨b,?_,Category.comp_id _⟩
    apply pullback.hom_ext
    · rw [Category.assoc,ej,h]
    · apply unique_over_open A.resolves.isPullback (i := b ≫ t)
      · rw [Category.assoc,← pullback.condition,← Category.assoc _ (pullback.fst B.t A.q),
          Category.assoc b (E.T.j ≫ comparison E),ej,Category.assoc b t,ht,Category.assoc]
      · rw [Category.assoc,← pullback.condition,← Category.assoc,h,Category.assoc b t,ht,Category.assoc]

theorem comparison_birat : Birat (comparison E) := by
  have := comparison_dom E
  have : IsDominant E.T.j := ⟨E.T.dense⟩
  exact ⟨_,E.T.j,inferInstance,inferInstance,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (comparison_square E).flip inferInstance,
    inferInstance⟩

/-- No condition on the number of lifts in `E.T`, only on the image in the
other endpoint. The map is contravariant, as in `Whole.AtlasAction`. -/
abbrev chartObj (A : Part I J f hp) : SchFT ℂ := by
  have : IsSFT (pullback.snd B.t A.q ≫ A.N.π) := by
    have : IsSFT A.N.π := (model A.N.π).sft
    have : IsSFT B.t := by
      have : IsSFT I.obj.π := I.objFT
      have : IsSFT (B.t ≫ I.obj.π) := by change IsSFT (B.t ≫ I.base); rw [← I.compat]; exact I.arrFT
      exact IsSFT.of_comp B.t I.obj.π
    constructor
  exact ⟨_,pullback.snd B.t A.q ≫ A.N.π⟩

abbrev toChart : model E.T.π ⟶ chartObj A :=
  ⟨comparison E,by
    change comparison E ≫ pullback.snd B.t A.q ≫ A.N.π = E.T.π
    rw [← Category.assoc (comparison E),pullback.lift_snd,E.wv]⟩

def endpoints (x : (chartObj A).ratPt) := (source E).pt '' ((toChart E).pt ⁻¹' {x})

theorem object_map (h : ∀ x, (endpoints E x).Finite) :
    ∃ a : pullback B.t A.q ⟶ A.N.Y, comparison E ≫ a = E.u ∧
      a ≫ A.N.π = pullback.snd B.t A.q ≫ A.N.π := by
  have : IsProper (toChart E).hom := comparison_proper E
  have : AlgebraicGeometry.IsReduced (model E.T.π).X := Smooth.isReduced E.T.π
  let z := pullback.snd B.t A.q ≫ A.N.π
  have hn : nnNormal (chartObj A).X := fun x ↦ ⟨(z.smoothAt x).isDomain,normal_of_smooth z x⟩
  exact collapse (toChart E) (source E) hn (comparison_birat E) h
end Positive.TheoremSix.Isolated.Strict46
