import DengHolomorphicGerm
import DengSNC
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! # Sub-polar removal on the actual complex fibre of an algebraic SNC pair

A full logarithmic chart, including its unit coordinates, supplies a single
regular generator of the reduced boundary ideal. Its product identity is one
of functions, not just of supports. In particular the filter used to measure
growth maps onto the full punctured neighbourhood in the chart. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {n : ℕ} {f : OffOn D U → ℂ}

/-- The equation includes all coordinates, since the tangential ones in an
algebraic log chart are units at the centre. Works also at interior points. -/
theorem snc_log_equation (hD : SNC Y.π D) (y : Y.ratPt) :
    ∃ (a : Equation D y) (n : ℕ) (φ : Y.ratPt → Cn n), HolIsoAt φ y ∧
      ∀ p, a.evalFn p = ∏ i, φ p i := by
  classical
  obtain ⟨z, hz⟩ := hD.exists_logChart y.val.support rfl
  choose w hw he using fun i => Y.X.exists_regAt (z i)
  have hc : Y.π.Chart y.val.support (fun i => w i y.val.support) := by
    simp_rw [he]; exact hz.chart
  have hr : Y.X.RegAt y.val.support (∏ i, w i) :=
    (Y.X.regAtSubring y.val.support).prod_mem fun i _ => hw i
  have hg : (boundaryIdeal D).stalk y.val.support = Ideal.span {(∏ i, w i) y.val.support} := by
    rw [Finset.prod_apply]; simp_rw [he]; exact hz.eqn
  refine ⟨⟨_, hr, hg⟩, _, _, hc.holIsoAt_an (x := y) w hw, fun p => ?_⟩
  exact map_prod p.val.eval w Finset.univ

/-- We transport the entire germ, not just estimates along test curves. -/
theorem map_punctOn_log (a : Equation D y) (hD : IsClosed D) (hU : U ∈ 𝓝 y)
    {φ : Y.ratPt → Cn n} (hφ : HolIsoAt φ y) (he : ∀ p, a.evalFn p = ∏ i, φ p i) :
    map (fun p : OffOn D U => φ p.val.val) (punctOn D y U) =
      𝓝[{q : Cn n | (∏ i, q i) ≠ 0}] (φ y) := by
  change map (φ ∘ fun p : OffOn D U => p.val.val) _ = _
  rw [← map_map, a.map_punctOn hD hU]
  ext s
  simp only [← Filter.eventually_mem_set, eventually_nhdsWithin_iff,
    ← hφ.map_nhds_eq, eventually_map, Set.mem_ofPred_eq, he]

theorem OffOn.holAt_scalarRep_at (hD : IsClosed D) (hU : IsOpen U)
    {p : OffOn D U} (hf : HolAt f p) : HolAt (OffOn.scalarRep f) p.val.val := by
  classical
  let r (z : Y.ratPt) : OffOn D U :=
    if h : z.val.support ∉ D ∧ z ∈ U then ⟨⟨z, h.1⟩, h.2⟩ else p
  have hmem : ∀ᶠ z in 𝓝 p.val.val, z.val.support ∉ D ∧ z ∈ U := by
    have ht : Continuous (fun z : Y.ratPt => z.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    exact ((hD.isOpen_compl.preimage ht).eventually_mem p.val.property).and
      (hU.eventually_mem p.property)
  have he : id =ᶠ[𝓝 p.val.val] fun z => (r z).val.val := by
    filter_upwards [hmem] with z hz
    simp [r, hz]
  have hr : HolAt r p.val.val := regAt_subtype.mpr (regAt_subtype.mpr (regAt_id.congr he))
  have h0 : r p.val.val = p := by
    apply Subtype.ext; apply Subtype.ext; exact he.self_of_nhds.symm
  have hf' : HolAt f (r p.val.val) := by rw [h0]; exact hf
  apply (hf'.comp hr).congr
  filter_upwards [he] with z hz
  exact (OffOn.scalarRep_apply f (r z)).symm.trans (congrArg (OffOn.scalarRep f) hz.symm)

/-- The scalar removal theorem with the image filter spelled out. -/
theorem existsUnique_holOs_log (a : Equation D y) (hD : IsClosed D)
    (hU : IsOpen U) (hy : y ∈ U) {φ : Y.ratPt → Cn n} (hφ : HolIsoAt φ y)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    (hf : ∀ᶠ p in punctOn D y U, HolAt f p)
    {ε C : ℝ} (hε : ε < 1)
    (hb : ∀ᶠ p in punctOn D y U, ‖f p‖ ≤ C * a.radius p.val.val ^ (-ε)) :
    ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
  let Q (z : Cn n) := ∏ i, z i
  let l := 𝓝[{z | Q z ≠ 0}] (φ y)
  have hm : map (fun p : OffOn D U => φ p.val.val) (punctOn D y U) = l :=
    map_punctOn_log a hD (hU.mem_nhds hy) hφ he
  obtain ⟨ψ, hψ, hl, hr⟩ := hφ.exists_inverse
  let F := OffOn.scalarRep f ∘ ψ
  have ht : Tendsto (fun p : OffOn D U => p.val.val) (punctOn D y U) (𝓝 y) := by
    rw [Tendsto, a.map_punctOn hD (hU.mem_nhds hy)]; exact nhdsWithin_le_nhds
  have hleft : ∀ᶠ p in punctOn D y U, ψ (φ p.val.val) = p.val.val := ht.eventually hl
  have hF : ∀ᶠ p in punctOn D y U, F (φ p.val.val) = f p := by
    filter_upwards [hleft] with p hp
    simp only [F, Function.comp_apply, hp, OffOn.scalarRep_apply]
  have hreg : ∀ᶠ z in l, AnalyticAt ℂ F z := by
    rw [← hm, eventually_map]
    filter_upwards [hleft, hf, ht.eventually (hφ.holAt.continuousAt.tendsto.eventually hψ.eventually)]
      with p hp hfp hψp
    have hfp' : HolAt (OffOn.scalarRep f) (ψ (φ p.val.val)) := by
      rw [hp]; exact OffOn.holAt_scalarRep_at hD hU hfp
    exact holAt_iff.mp (hfp'.comp hψp)
  have hbound : ∀ᶠ z in l, ‖F z‖ ≤ C * ‖Q z‖ ^ (-ε) := by
    rw [← hm, eventually_map]
    filter_upwards [hF, hb] with p hp h
    rw [hp, show Q (φ p.val.val) = a.evalFn p.val.val from (he _).symm]
    exact h
  obtain ⟨g, hg, hgf⟩ := removable_snc_of_rpow (s := Finset.univ) (x := φ y) hreg hε hbound
  have hcomp : HolAt (g ∘ φ) y := (holAt_of_analyticAt hg).comp hφ.holAt
  let b := holGerm y (g ∘ φ)
  have hbg : ∀ᶠ p in 𝓝 y, b.rep p = g (φ p) := rep_holGerm hcomp
  have hgf' : ∀ᶠ p in punctOn D y U, g (φ p.val.val) = F (φ p.val.val) := by
    have hg' : g =ᶠ[map (fun p : OffOn D U => φ p.val.val) (punctOn D y U)] F := by
      rw [hm]; exact hgf
    exact eventually_map.mp hg'
  have hbf : ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
    filter_upwards [ht.eventually hbg, hgf', hF] with p hp hg' hf' using hp.trans (hg'.trans hf')
  refine ⟨b, hbf, ?_⟩
  intro c hc
  have hψy : ψ (φ y) = y := hl.self_of_nhds
  have ha (u : HolOs y) : AnalyticAt ℂ (u.rep ∘ ψ) (φ y) := by
    have hu : HolAt u.rep (ψ (φ y)) := hψy.symm ▸ u.holAt_rep
    exact holAt_iff.mp (hu.comp hψ)
  have heq : (c.rep ∘ ψ) =ᶠ[l] (b.rep ∘ ψ) := by
    rw [← hm, Filter.EventuallyEq, eventually_map]
    filter_upwards [hleft, hc, hbf] with p hp hcp hbp
    simp only [Function.comp_apply, hp, hcp, hbp]
  obtain ⟨hq, hne⟩ := regular_product (s := Finset.univ) (q := fun i (z : Cn n) => z i)
    (fun i _ => regular_coordinate (φ y) i)
  have hcb := analytic_eq_of_off hq hne (ha c) (ha b) heq
  apply HolOs.ext_rep
  filter_upwards [hφ.holAt.continuousAt.tendsto.eventually hcb, hl] with p hp hi
  change ψ (φ p) = p at hi
  simpa only [Function.comp_apply, hi] using hp

/-- No chart data or nonzero differential is required, even at crossings. -/
theorem existsUnique_offOn_snc (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hf : ∀ᶠ p in punctOn D y U, HolAt f p)
    (hb : ∀ a : Equation D y, ∃ ε C : ℝ, ε < 1 ∧ 0 < C ∧
      ∀ᶠ p in punctOn D y U, ‖f p‖ ≤ C * a.radius p.val.val ^ (-ε)) :
    ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
  obtain ⟨a, n, φ, hφ, he⟩ := snc_log_equation hD y
  obtain ⟨ε, C, hε, -, h⟩ := hb a
  exact existsUnique_holOs_log a hD.isClosed hU hy hφ he hf hε h

/-- The scalar zero-weight criterion on a scheme with SNC boundary. -/
theorem Slow.existsUnique_snc (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hf : ∀ᶠ p in punctOn D y U, HolAt f p)
    (hb : ∀ a : Equation D y, Slow (punctOn D y U) (fun p => a.radius p.val.val) (norm ∘ f)) :
    ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p := by
  apply existsUnique_offOn_snc hD hU hy hf
  intro a
  obtain ⟨C, hC, h⟩ := hb a (1/2) (by norm_num)
  exact ⟨1/2, C, by norm_num, hC, h⟩

#print axioms Slow.existsUnique_snc
#print axioms existsUnique_offOn_snc
#print axioms snc_log_equation
#print axioms map_punctOn_log
#print axioms existsUnique_holOs_log
end Positive.Active.Deng
end
