import ComponentHorizontal

/-! # Finite comparison with the original atlas

Comparison uses the absolute complex atlas. This is the product occurring
in `ChartStep`, so at this stage the local representatives must be available
on all the complex fibres indexed by embeddings of the field.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H]

/-- The three Cartesian and commutativity conditions on a scalar extension. -/
structure ScalarAtlas (D : Atlas S) (J₀ : ComplexAtlas R₀) where
  u : R₀.U ⟶ D.U
  r : R₀.R ⟶ D.R
  base : IsPullback J₀.base u (terminal.from _) (terminal.from _)
  target : IsPullback r R₀.t D.t u
  source : R₀.s ≫ u = r ≫ D.s

namespace ScalarAtlas
variable {J₀ : ComplexAtlas R₀} (P : ScalarAtlas D J₀)

/-- A closed node followed by any finite modification maps finitely into
    the scalar extension. The object comparison is uniquely determined. -/
theorem finite_map (hc : IsClosedImmersion (prod.lift W.π a))
    {X : SchFT ℂ} (w : X ⟶ W) [IsFinite w.hom] :
    ∃ f : X ⟶ J₀.obj, IsFinite f.hom ∧ f.hom ≫ P.u = w.hom ≫ a ∧
      ∀ g : X ⟶ J₀.obj, g.hom ≫ P.u = w.hom ≫ a → g = f := by
  let pb := IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U
  let i := pb.isoPullback ≪≫ P.base.isoPullback.symm
  have hu : i.hom ≫ P.u = prod.snd := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, P.base.isoPullback_inv_snd,
      pb.isoPullback_hom_snd]
  have hb : i.hom ≫ J₀.base = prod.fst := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, P.base.isoPullback_inv_fst,
      pb.isoPullback_hom_fst]
  let m := w.hom ≫ prod.lift W.π a ≫ i.hom
  have h : m ≫ J₀.base = X.π := by
    unfold m
    rw [Category.assoc, Category.assoc, hb, prod.lift_fst, w.over]
  have k : m ≫ P.u = w.hom ≫ a := by
    unfold m
    rw [Category.assoc, Category.assoc, hu, prod.lift_snd]
  refine ⟨⟨m,h⟩, inferInstanceAs (IsFinite m), k, ?_⟩
  intro g hg
  exact SFT.Hom.ext (P.base.hom_ext (g.over.trans h.symm) (hg.trans k.symm))

/-- An arrow over `D` comparing two complex objects lifts uniquely along the
    target square. Its source is determined by the base and the projection. -/
theorem arrow_map (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (l : R.R ⟶ D.R)
    (ht : l ≫ D.t = R.t ≫ f.hom ≫ P.u) (hs : R.s ≫ f.hom ≫ P.u = l ≫ D.s) :
    ∃ b : R.R ⟶ R₀.R, b ≫ R₀.s = R.s ≫ f.hom ∧ b ≫ R₀.t = R.t ≫ f.hom ∧ b ≫ P.r = l := by
  let b := P.target.lift l (R.t ≫ f.hom) (by rw [Category.assoc]; exact ht)
  have hb : b ≫ R₀.t = R.t ≫ f.hom := P.target.lift_snd ..
  have hr : b ≫ P.r = l := P.target.lift_fst ..
  refine ⟨b, P.base.hom_ext ?_ ?_, hb, hr⟩
  · rw [Category.assoc,J₀.compat,← Category.assoc,hb,Category.assoc,Category.assoc,
      f.over, J.compat]
  · rw [Category.assoc,P.source,← Category.assoc,hr,Category.assoc,hs]

/-- Both comparison morphisms for an arbitrary clopen subatlas. -/
theorem component_maps (J : ComplexAtlas R) (hc : IsClosedImmersion (prod.lift W.π a))
    [IsFinite p.hom] (e : J.obj ⟶ N) [IsClosedImmersion e.hom]
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s) :
    ∃ f : J.obj ⟶ J₀.obj, IsFinite f.hom ∧ f.hom ≫ P.u = (e ≫ p).hom ≫ a ∧
      ∃ b : R.R ⟶ R₀.R, b ≫ R₀.s = R.s ≫ f.hom ∧ b ≫ R₀.t = R.t ≫ f.hom ∧ b ≫ P.r = l := by
  have : IsFinite (e ≫ p).hom := inferInstanceAs (IsFinite (e.hom ≫ p.hom))
  obtain ⟨f,hf,hu,_⟩ := P.finite_map hc (e ≫ p)
  exact ⟨f,hf,hu,P.arrow_map J f l (by rw [hu]; exact tgt.w) (by rw [hu]; exact src)⟩

#print axioms finite_map
#print axioms arrow_map
#print axioms component_maps
end ScalarAtlas
end Positive.Active
end
