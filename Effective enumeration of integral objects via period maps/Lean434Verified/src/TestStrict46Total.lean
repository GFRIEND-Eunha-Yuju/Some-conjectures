import TestStrict46Glue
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

section Square
variable {X Y : Scheme.{0}} {a : X ⟶ B.U} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
  {G : AtlasAction B a π} {q : Y ⟶ X} {L : AtlasAction B (q ≫ a) ρ}

/-- Both actual atlas pullbacks, with the target-to-source orientation. -/
def Both.iso (g : Both G) : pullback B.t a ≅ pullback B.s a := IsPullback.isoPullback g

theorem Both.fst (g : Both G) : g.iso.hom ≫ pullback.fst B.s a = pullback.fst B.t a :=
  IsPullback.isoPullback_hom_fst g

theorem Both.snd (g : Both G) : g.iso.hom ≫ pullback.snd B.s a = G.act :=
  IsPullback.isoPullback_hom_snd g

theorem Both.square (g : Both G) (d : Both L) (h : L.Equivariant G q) :
    d.iso.hom ≫ down B.s a q = down B.t a q ≫ g.iso.hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,d.fst,Category.assoc,g.fst,pullback.lift_fst]
  · rw [Category.assoc,pullback.lift_snd,← Category.assoc,d.snd,Category.assoc,g.snd]
    exact (h L.universal_carries).choose_spec.symm
end Square

variable (S : Split I)
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : S.complex.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part S.complex J f hp} (E : A.Arrows)
    (C : AtlasAction S.atlas A.q A.N.π)
    (G : AtlasAction B (entire S A.q) (structureMap S A.N.π))

abbrev sumMap {X Y : Scheme.{0}} (q : Y ⟶ X) := coprod.map q (𝟙 S.zero.toScheme)

/-- The modification and its actual resolved comparisons, including the
arrow over the identity summand. -/
structure Matches : Prop where
  both : Both G
  pos : (ambient I S.e S.sat C).Equivariant G coprod.inl
  zero : (zeroAction S).Equivariant G coprod.inr

theorem modificationBoth : Both C :=
  IsPullback.of_iso_pullback ⟨C.source.symm⟩ (modificationIso C) (pullback.lift_fst ..) (pullback.lift_snd ..)

theorem match_exists : ∃ G : AtlasAction B (entire S A.q) (structureMap S A.N.π), Matches S C G := by
  obtain ⟨G,g,h,k⟩ := attachZero S C (modificationBoth S C)
  exact ⟨G,g,h,k⟩

variable {C G}

theorem Matches.recovers (h : Matches S C G) :
    Carries G.act (E.d ≫ S.arrow) (E.v ≫ coprod.inl) (E.u ≫ coprod.inl) := by
  apply h.pos
  exact (ambientCarries I S.e S.sat C).mpr ⟨E.d,rfl,E.right.symm,forced E C.act C.source⟩

theorem Matches.identity (h : Matches S C G) :
    Carries G.act (zeroArrow S) ((zeroAtlas S).t ≫ coprod.inr) ((zeroAtlas S).s ≫ coprod.inr) := by
  apply h.zero
  let K := RestrictedAtlas.complex I S.zeroInc (zero_sat S)
  exact (ambientCarries I S.zeroInc (zero_sat S) (trivialAction K)).mpr
    ⟨𝟙 _,Category.id_comp _,by simp,by change _ ≫ pullback.fst _ _ ≫ _ = _; rw [pullback.lift_fst_assoc,Category.id_comp]⟩

section Cover
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}
    (e : pullback (source E) q ≅ pullback (target E) q)

/-- On the whole node we recover the prescribed algebraic identification
on *all* scheme-valued resolved tests, not just on the generic open. -/
def Complete (h : Matches S C G) : Prop :=
  ∃ L : AtlasAction B (sumMap S q.hom ≫ entire S A.q) (structureMap S Y.π),
    ∃ d : Both L, L.Equivariant G (sumMap S q.hom) ∧
      d.iso.hom ≫ down B.s (entire S A.q) (sumMap S q.hom) =
        down B.t (entire S A.q) (sumMap S q.hom) ≫ h.both.iso.hom ∧
      (zeroAction S).Equivariant L coprod.inr ∧
      ∀ {T : Scheme.{0}} (r : T ⟶ E.T.Y) (x : T ⟶ Y.X) (w : x ≫ q.hom = r ≫ E.u),
        Carries L.act ((r ≫ E.d) ≫ S.arrow) (run e r x w ≫ coprod.inl) (x ≫ coprod.inl)

theorem complete (h : Matches S C G) (k : Double E e C) : Complete S E e h := by
  obtain ⟨D,ι,eq,ext,hf,hs,_⟩ := k
  have hd : Both D := IsPullback.of_iso_pullback ⟨D.source.symm⟩ ι hf hs
  obtain ⟨L,d,glue,u,v⟩ := attachCover S C h.pos h.zero D hd eq
  refine ⟨L,d,glue,h.both.square d glue,v,?_⟩
  intro T r x w
  exact u ((ambientCarries I S.e S.sat D).mpr ⟨_,rfl,ext r x w⟩)
end Cover
end Positive.TheoremSix.Isolated.Strict46
