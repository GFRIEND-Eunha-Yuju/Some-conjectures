import GenusSliceBridge40

/-! # The zero-dimensional base case for Cartier slicing -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice

/-- Each analytic point has a chart in `ℂ⁰`, so every raw section is regular
at every point. In particular, the trivial line suffices to generate each stalk. -/
theorem span_dim_zero {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π] (hd : Pure Y.π 0)
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (hv : F.VB) (x : Y.ratPt) :
    FinitePresent.lineSpan F x = ⊤ := by
  have isolated (y : Y.ratPt) : ∀ᶠ z in 𝓝 y, z = y := by
    have hdim : HasDim y 0 := hd _ ▸ Y.π.hasDim_an y
    obtain ⟨e, hy⟩ := hdim
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    exact e.toOpenPartialHomeomorph.injOn hz hy (Subsingleton.elim _ _)
  refine FinitePresent.lineSpan_of_generated (M := F) (L := 1) ?_ x
  rw [ModSh.twist_one]
  intro p _
  -- Use the local generators without changing their underlying raw sections.
  obtain ⟨_, _, U, hU, hgen⟩ := hv.ft p
  refine top_unique ((hgen.generatedOn p (mem_of_mem_nhds hU)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, _, rfl⟩
  refine ⟨s, ?_, rfl⟩
  intro y _
  obtain ⟨t, ht, et⟩ := F.exists_regAt (s y)
  apply ht.congr
  filter_upwards [isolated y] with z hz
  subst z
  exact et

end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
