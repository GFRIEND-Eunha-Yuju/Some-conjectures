import TestStrict46Total
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open CategoryTheory.Limits Frame44 Whole Part.Arrows
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
variable (S : Split I)

section Restrict
variable {X Y : Scheme.{0}}

/-- The positive part is the full base change, not just a subscheme of it. -/
theorem positive_square (a : X ⟶ S.atlas.U) :
    IsPullback coprod.inl a (entire S a) S.e.hom := by
  refine (IsOpenImmersion.isPullback a coprod.inl S.e.hom (entire S a) (coprod.inl_desc ..) ?_).flip
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage,Scheme.Hom.coe_opensRange,Scheme.Hom.coe_opensRange]
  have hcomp := isCompl_range_inl_inr X S.zero.toScheme
  ext z
  by_cases hz : z ∈ range (coprod.inl : X ⟶ X ⨿ S.zero.toScheme)
  · refine iff_of_true ?_ hz
    obtain ⟨v,rfl⟩ := hz
    change ((coprod.inl ≫ entire S a) : X ⟶ B.U) v ∈ range S.e.hom
    rw [entire,coprod.inl_desc]; exact ⟨a v,rfl⟩
  · refine iff_of_false ?_ hz
    have hz' : z ∈ range (coprod.inr : S.zero.toScheme ⟶ X ⨿ S.zero.toScheme) := by
      rw [← hcomp.compl_eq]; exact hz
    obtain ⟨v,rfl⟩ := hz'
    change ¬ ((coprod.inr ≫ entire S a) : S.zero.toScheme ⟶ B.U) v ∈ range S.e.hom
    rw [entire,coprod.inr_desc,S.positive]; exact fun h ↦ h v.property

/-- Restrict a putative source morphism without assuming any unit,
cocycle, equivariance or behaviour on the two summands. -/
theorem restrict_source {i : X ⟶ Y} {a : X ⟶ S.atlas.U} {b : Y ⟶ B.U}
    (sq : IsPullback i a b S.e.hom)
    (u : pullback B.t b ⟶ Y) (hu : u ≫ b = pullback.fst B.t b ≫ B.s) :
    ∃ v : pullback S.atlas.t a ⟶ X, v ≫ a = pullback.fst S.atlas.t a ≫ S.atlas.s := by
  let r := pullback.fst S.atlas.t a
  let t := pullback.snd S.atlas.t a
  have w : (r ≫ S.arrow) ≫ B.t = (t ≫ i) ≫ b := by
    rw [Category.assoc,(RestrictedAtlas.target I S.e S.sat).w,Category.assoc t,sq.w,
      ← Category.assoc r,← Category.assoc t]
    exact congrArg (· ≫ S.e.hom) pullback.condition
  let l := pullback.lift _ _ w
  have v : (l ≫ u) ≫ b = (r ≫ S.atlas.s) ≫ S.e.hom := by
    rw [Category.assoc,hu,← Category.assoc,show l ≫ pullback.fst B.t b = _ from pullback.lift_fst ..,
      Category.assoc,(RestrictedAtlas.source_isPullback I S.e S.sat).w,Category.assoc]
  exact ⟨sq.lift _ _ v,sq.lift_snd _ _ v⟩
end Restrict

variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : S.complex.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part S.complex J f hp} (E : A.Arrows)

/-- This includes covers not constructed by gluing, and does not prescribe
anything about their restrictions to the zero-dimensional components. -/
def EntireFailure : Prop := Failure E ∧
  (¬ ∃ a : pullback B.t (entire S A.q) ⟶ A.N.Y ⨿ S.zero.toScheme,
    a ≫ entire S A.q = pullback.fst B.t (entire S A.q) ≫ B.s) ∧
  ∀ {Y : Scheme.{0}} (q : Y ⟶ A.N.Y ⨿ S.zero.toScheme) [Etale q] [IsFinite q] [Surjective q],
    ¬ ∃ b : pullback B.t (q ≫ entire S A.q) ⟶ Y,
      b ≫ q ≫ entire S A.q = pullback.fst B.t (q ≫ entire S A.q) ≫ B.s

theorem entire_failure (h : Failure E) : EntireFailure S E := by
  have sq := positive_square S A.q
  refine ⟨h,?_,?_⟩
  · rintro ⟨a,ha⟩; exact h.1.2 (restrict_source S sq a ha)
  intro Y q _ _ _
  rintro ⟨b,hb⟩
  let i : A.N.Y ⟶ A.N.Y ⨿ S.zero.toScheme := coprod.inl
  let p := pullback.snd q i
  have : IsSFT A.N.π := (model A.N.π).sft
  have : IsSFT (p ≫ A.N.π) := by constructor
  let X : SchFT ℂ := ⟨_,p ≫ A.N.π⟩
  let r : X ⟶ model A.N.π := ⟨p,rfl⟩
  have : Etale r.hom := inferInstanceAs (Etale p)
  have : IsFinite r.hom := inferInstanceAs (IsFinite p)
  have : Surjective r.hom := inferInstanceAs (Surjective p)
  apply h.2.2 r
  exact restrict_source S ((IsPullback.of_hasPullback q i).paste_vert sq) b hb

end Positive.TheoremSix.Isolated.Strict46
