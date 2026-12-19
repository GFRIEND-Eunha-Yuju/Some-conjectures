import TestNormal50Surface

/-! # The finite map covers an entire surface component

In particular the local tests need not concern maps supported on lower
dimensional subsets, even if the atlas is disconnected. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Topology TopologicalSpace Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Positive.Whole Positive.Whole.ConnectedCurve Positive.PathGeneration.AtlasReduction Positive.PathGeneration
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal50

/-- No flatness is required. A singular point of the normal source
precludes dimension zero or one. The finite image then has full dimension. -/
theorem covers_component {T X : Scheme.{0}} (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (r : T ⟶ X) [IsFinite r] [AlgebraicGeometry.IsIntegral T]
    (hn : nnNormal T) (t : T) (hs : ¬ IsRegularLocalRing (T.Os t))
    (hd : topologicalKrullDim X ≤ 2) :
    topologicalKrullDim T = 2 ∧ range r ∈ irreducibleComponents X ∧
      topologicalKrullDim ↥(range r) = 2 := by
  have high : 1 < Order.coheight t := lt_of_not_ge fun small ↦
    hs (Scheme.Hom.smoothAt_iff_regular.mp
      (Q478.TheoremSeven.smooth_normal_codim_one (r ≫ π) hn t small))
  have h2 : 2 ≤ Order.coheight t := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr high
  have dim : topologicalKrullDim T = 2 := le_antisymm (r.dim_le_of_locallyQuasiFinite.trans hd)
    (by simpa using (WithBot.coe_le_coe.mpr h2).trans (Scheme.coheight_le_dim t))
  have hs' : 1 < topologicalKrullDim T := by rw [dim]; norm_num
  rw [Scheme.topologicalKrullDim_eq,Order.krullDim_eq_iSup_height,lt_iSup_iff] at hs'
  obtain ⟨y,hy⟩ := hs'
  have ry : 1 < Order.height (r y) := lt_of_lt_of_le
    (WithBot.coe_lt_coe.mp (by simpa using hy))
    (Order.height_le_height_apply_of_strictMono r r.strictMono_of_locallyQuasiFinite y)
  have ry2 : 2 ≤ Order.height (r y) := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr ry
  obtain ⟨Z,i,hi,eq⟩ := exists_closedImmersion_range (range r) r.isClosedMap.isClosed_range
  obtain ⟨z,hz⟩ := eq.symm.subset (mem_range_self y)
  have dz : topologicalKrullDim Z = 2 := by
    refine le_antisymm (i.dim_le_of_locallyQuasiFinite.trans hd) (le_trans ?_ (Scheme.height_le_dim z))
    rw [← i.height_of_isClosedImmersion,hz]
    simpa using (WithBot.coe_le_coe.mpr ry2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ↑(Order.height (r y)))
  obtain ⟨C,hC,hc,sub⟩ := Normal46.surface_component i hd dz
  rw [eq] at sub
  have ir : IsIrreducible (range r) := by
    simpa only [image_univ] using (IrreducibleSpace.isIrreducible_univ T).image r r.continuous.continuousOn
  have er : range r = C := le_antisymm (hC.2 ir sub) sub
  rw [er]
  exact ⟨dim,hC,hc⟩

/-- A sufficient test independent of the deck transformation: only the
positive degrees of the *reduced* SNC fibre are involved. -/
def SNCVanish {T : Scheme.{0}} (ρ : T ⟶ Sp ℂ) (t : T.pt ℂ) : Prop :=
  ∀ (B : Scheme.{0}) (v : B ⟶ T), IsProjective v → Birat v → Smooth (v ≫ ρ) →
    ConnectedSpace ↥(red (pullback v t.hom)) →
    ∀ (L : Type) (_ : Finite L) (V : L → B.IdealSheafData), (v ≫ ρ).SNC V →
      (∀ k, IsIrreducible ((V k).support : Set B)) →
      (∀ y : B, v y = t.support ↔ ∃ k, y ∈ (V k).support) →
      ∀ q : ℕ, 0 < q → Subsingleton ((red (pullback v t.hom)).𝒪.self.H q)

theorem ExcessAt.not_vanish {T : Scheme.{0}} {ρ : T ⟶ Sp ℂ} {t : T.pt ℂ}
    {n : ℕ} (h : ExcessAt ρ t n) : ¬ SNCVanish ρ t := by
  intro van
  obtain ⟨B,v,p,b,s,c,⟨L,fl,V,snc,ir,eq⟩,_,q,pos,nt,_⟩ := h
  exact not_nontrivial_iff_subsingleton.mpr (van B v p b s c L fl V snc ir eq q pos) nt
end Positive.TheoremSix.Isolated.Normal50
end
