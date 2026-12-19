import DengLineMonic
import DengDominance

/-! # Identity principle on an SNC complement at a boundary point

The analytic functions may have essential singularities. Instead of extending
these functions, extend the bounded indicator of *local equality*. It is
locally constant by the identity principle in the smooth open, and a continuous
extension of a two-valued function cannot oscillate at the centre. This gives
an identity theorem in the punctured filter without any bound on the metrics.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

/-- A clopen germ in a punctured SNC neighbourhood is empty or full. -/
theorem punctOn_clopen (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    {P : OffOn D U → Prop}
    (hc : ∀ᶠ p in punctOn D y U, ∀ᶠ q in 𝓝 p, P p ↔ P q)
    (hf : ∃ᶠ p in punctOn D y U, P p) : ∀ᶠ p in punctOn D y U, P p := by
  classical
  let f : OffOn D U → ℂ := fun p => if P p then 1 else 0
  have hhol : ∀ᶠ p in punctOn D y U, HolAt f p := by
    filter_upwards [hc] with p hp
    apply (show HolAt (fun _ : OffOn D U => f p) p from regAt_const).congr
    filter_upwards [hp] with q hq
    simp only [f, hq]
  obtain ⟨b, hb, _⟩ := existsUnique_offOn_snc hD hU hy hhol (by
    intro _
    refine ⟨0,1,zero_lt_one,zero_lt_one,?_⟩
    filter_upwards with p
    by_cases hp : P p <;> simp [f, hp])
  have ht := (punct_nhds D y).comp (punctOn_val D y U)
  have h1 : b.rep y = 1 := by
    apply tendsto_nhds_unique_of_frequently_eq (b.holAt_rep.continuousAt.tendsto.comp ht)
      tendsto_const_nhds
    refine (hf.and_eventually hb).mono ?_
    rintro p ⟨hp, he⟩
    exact he.trans (by simp [f, hp])
  filter_upwards [hb, ht.eventually (b.holAt_rep.continuousAt.eventually_ne
    (show b.rep y ≠ 0 by rw [h1]; exact one_ne_zero))] with p he hne
  by_contra h
  exact hne (he.trans (by simp [f, h]))

/-- Identity for functions defined only off the divisor; local agreement
on arbitrarily close open pieces suffices. -/
theorem punctOn_identity (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    {f g : Y.ratPt → ℂ}
    (hf : ∀ᶠ p in punctOn D y U, HolAt f p.val.val)
    (hg : ∀ᶠ p in punctOn D y U, HolAt g p.val.val)
    (he : ∃ᶠ p in punctOn D y U, f =ᶠ[𝓝 p.val.val] g) :
    ∀ᶠ p in punctOn D y U, f p.val.val = g p.val.val := by
  suffices h : ∀ᶠ p in punctOn D y U, f =ᶠ[𝓝 p.val.val] g from
    h.mono fun _ hp => hp.self_of_nhds
  apply punctOn_clopen hD hU hy _ he
  filter_upwards [hf, hg] with p hfp hgp
  have ht := (hol_val_val p).continuousAt.tendsto
  by_cases h : f =ᶠ[𝓝 p.val.val] g
  · filter_upwards [ht.eventually h.eventuallyEq_nhds] with q hq using iff_of_true h hq
  · obtain ⟨_, n, _, hφ, _⟩ := snc_log_equation hD p.val.val
    obtain ⟨e, he, _⟩ := hφ.exists_chart
    have hd : HasDim p.val.val n := ⟨e, he⟩
    have hn : ¬ ∃ᶠ q in 𝓝 p.val.val, f =ᶠ[𝓝 q] g := fun hh => h (hd.eventuallyEq hfp hgp hh)
    rw [not_frequently] at hn
    filter_upwards [ht.eventually hn] with q hq using iff_of_false h hq

/-- Typical application: equality after restriction through a map open at
arbitrarily close punctured points tests equality throughout the germ. -/
theorem offOn_identity (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    {f g : OffOn D U → ℂ}
    (hf : ∀ᶠ p in punctOn D y U, HolAt f p) (hg : ∀ᶠ p in punctOn D y U, HolAt g p)
    (he : ∃ᶠ p in punctOn D y U, f =ᶠ[𝓝 p] g) : f =ᶠ[punctOn D y U] g := by
  have ho : IsOpenEmbedding (fun p : OffOn D U => p.val.val) := by
    have ht : Continuous (fun p : Y.ratPt => p.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    exact (hD.isClosed.isOpen_compl.preimage ht).isOpenEmbedding_subtypeVal.comp
      (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  have he' : ∃ᶠ p in punctOn D y U,
      OffOn.scalarRep f =ᶠ[𝓝 p.val.val] OffOn.scalarRep g := by
    apply he.mono
    intro p hp
    rw [← ho.map_nhds_eq p, EventuallyEq, eventually_map]
    filter_upwards [hp] with q hq
    simp only [OffOn.scalarRep_apply, hq]
  have h := punctOn_identity hD hU hy (hf.mono fun _ hp =>
    OffOn.holAt_scalarRep_at hD.isClosed hU hp) (hg.mono fun _ hp =>
    OffOn.holAt_scalarRep_at hD.isClosed hU hp) he'
  simpa only [EventuallyEq, OffOn.scalarRep_apply] using h

#print axioms punctOn_clopen
#print axioms punctOn_identity
#print axioms offOn_identity
end Positive.Active.Deng
end
