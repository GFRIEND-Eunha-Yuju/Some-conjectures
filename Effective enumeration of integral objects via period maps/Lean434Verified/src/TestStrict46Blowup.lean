import TestStrict46Select
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open TopologicalSpace Set AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Positive Positive.Resolved
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46

variable {X Y : Scheme.{0}} {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

/-- Closed sets are given their reduced structure *before* base change.
Étale pullback preserves this structure, not merely the underlying set. -/
theorem reduced_comap (f : Y ⟶ X) [Etale f] (Z : Closeds X) :
    (vanishingIdeal Z).comap f = vanishingIdeal (Z.preimage f.continuous) := by
  let J := vanishingIdeal Z
  have : AlgebraicGeometry.IsReduced J.subscheme := inferInstanceAs
    (AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme)
  have h : AlgebraicGeometry.IsReduced (J.comap f).subscheme :=
    Smooth.isReduced ((J.comapIso f).hom ≫ pullback.snd f J.subschemeι)
  have hz : J.support = Z := SetLike.coe_injective (coe_support_vanishingIdeal Z)
  change J.comap f = _
  rw [← vanishingIdeal_support_of_reduced (J.comap f),support_comap,hz]

/-- The intermediate stages of the tower need not be smooth. -/
def Cartesian (B : Atlas (Sp ℂ)) {X : Scheme.{0}} (q : X ⟶ B.U) : Prop :=
  ∃ (T : Scheme.{0}) (d : T ⟶ B.R) (u v : T ⟶ X),
    IsPullback d u B.s q ∧ IsPullback d v B.t q

namespace Cartesian
variable {q : X ⟶ B.U}

theorem start (B : Atlas (Sp ℂ)) : Cartesian B (𝟙 B.U) :=
  ⟨B.R,𝟙 _,B.s,B.t,IsPullback.id_horiz _,IsPullback.id_horiz _⟩

theorem source (c : Cartesian B q) :
    ∃ a : pullback B.t q ⟶ X, a ≫ q = pullback.fst B.t q ≫ B.s := by
  obtain ⟨T,d,u,v,s,t⟩ := c
  exact ⟨t.lift _ _ pullback.condition ≫ u,by rw [Category.assoc,← s.w,← Category.assoc,t.lift_fst]⟩

/-- An invariant ideal need not be a smooth centre. Both *actual*
pullbacks of its blowup are blowups of a common ideal. -/
theorem step {T : Scheme.{0}} {d : T ⟶ B.R} {u v : T ⟶ X}
    (s : IsPullback d u B.s q) (t : IsPullback d v B.t q)
    {K : X.IdealSheafData} {p : Y ⟶ X} (hp : K.IsBlowup p) (eq : K.comap u = K.comap v) :
    Cartesian B (p ≫ q) := by
  have : Etale u := MorphismProperty.of_isPullback (P := @Etale) s inferInstance
  have : Etale v := MorphismProperty.of_isPullback (P := @Etale) t inferInstance
  let j := pullback.snd p v
  have hj : (K.comap u).IsBlowup j := eq.symm ▸ hp.baseChangeFlat (IsPullback.of_hasPullback p v)
  have h : (K.comap (j ≫ u)).IsCartier := by rw [comap_comp]; exact hj.isCartier
  have sq := hp.isPullback hj (hp.lift_fac _ h)
  exact ⟨_,j ≫ d,_,_,sq.flip.paste_horiz s,(IsPullback.of_hasPullback p v).flip.paste_horiz t⟩

/-- No equivariance datum on the blowup or the singular locus is an
input. Both are induced from the two étale legs of the atlas. -/
theorem blow_singular (I : ComplexAtlas B) (c : Cartesian B q)
    [LocallyOfFinitePresentation (q ≫ I.obj.π)] {p : Y ⟶ X}
    (hp : (vanishingIdeal (q ≫ I.obj.π).smoothLocus.compl).IsBlowup p) :
    Cartesian B (p ≫ q) := by
  obtain ⟨T,d,u,v,s,t⟩ := c
  have : Etale u := MorphismProperty.of_isPullback (P := @Etale) s inferInstance
  have : Etale v := MorphismProperty.of_isPullback (P := @Etale) t inferInstance
  have e : u ≫ q ≫ I.obj.π = v ≫ q ≫ I.obj.π := by
    rw [← Category.assoc,← s.w,← Category.assoc v,← t.w,Category.assoc,Category.assoc,I.compat]
  apply step s t hp
  rw [reduced_comap,reduced_comap]
  apply congrArg vanishingIdeal
  ext z
  change u z ∉ (q ≫ I.obj.π).smoothLocus ↔ v z ∉ (q ≫ I.obj.π).smoothLocus
  rw [smooth_at_image,smooth_at_image,e]
end Cartesian

/-- Use the new choice with the original period input via `on_model`.
In particular a cartesian resolution cannot occur in the bad branch. -/
theorem AllBad.excludes [AlgebraicGeometry.IsReduced I.obj.X] (bad : AllBad I)
    {N : Resolution.Model (I.obj.π.smoothLocus.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}
    (hq : N.Resolves I.obj.π.smoothLocus.ι I.obj.π q) : ¬ Cartesian B q := by
  obtain ⟨⟨E⟩,fail⟩ := bad.2.2.2 (ofModel (I := I) hq)
  exact fun c ↦ (fail E).1.1.2 c.source
end Positive.TheoremSix.Isolated.Strict46
