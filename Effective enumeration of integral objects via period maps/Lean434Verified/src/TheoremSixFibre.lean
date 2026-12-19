import TheoremSixNormal
import ResolutionCover

/-!
# §6. Two local tests for descent with the given real group

The geometric test uses the actual scheme fibre. The other test uses only
stabilizers of the observed values. It first constructs a normalized section
on a compact fibre and then extends it as germs. The test can vary with the
exceptional point. No estimate or enumeration choice enters these arguments.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
namespace Positive.TheoremSix
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open FibreNerve

section Cells
variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {s : (Sp K).pt ℂ}

/-- Dimensions may vary across the smooth source. The test involves no
period data and no choice of a common chart dimension. -/
theorem vanishing_of_covered [Smooth ρ] {S : Set (ρ.An s)}
    (cov : Covered S) (ne : S.Nonempty) : VanishingLoops S := by
  obtain ⟨f, pieces, filled, cover⟩ := cov
  refine filled.vanishing ?_ pieces ne cover
  intro y
  obtain ⟨c, hy⟩ := (ρ.smoothAt y.val.support).hasDim_an (x := y)
  let e := c.toOpenPartialHomeomorph
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hy))
  let d := e.symm.restrOpen (Metric.ball (e y) r) Metric.isOpen_ball
  have he : d.source = Metric.ball (e y) r := inter_eq_self_of_subset_right sub
  have hs : ContractibleSpace d.source := by
    rw [he]
    exact (convex_ball (e y) r).contractibleSpace ⟨e y, Metric.mem_ball_self hr⟩
  have := d.toHomeomorphSourceTarget.contractibleSpace_iff.mp hs
  refine ⟨d.target, d.open_target, ?_, inferInstance⟩
  have hm := d.map_source (show e y ∈ d.source from he.symm ▸ Metric.mem_ball_self hr)
  change e.symm (e y) ∈ d.target at hm
  rwa [e.left_inv hy] at hm

/-- A triangulated cover by smooth closed branches with dense affine cells
is checked on the scheme fibre, allowing nilpotents on the fibre itself. -/
theorem vanishing_of_cells [Smooth ρ] [T2Space (ρ.An s)] {p : Y ⟶ X} [IsProjective p]
    (wp : p ≫ π = ρ) (x : π.An s) (h : CellCover (pullback.snd p x.val.hom)) :
    VanishingLoops (p.an wp ⁻¹' {x}) :=
  vanishing_of_covered (h.fibre p wp x)
    (isConnected_iff_connectedSpace.mpr (h.intrinsic p wp x).connectedSpace).nonempty

open Scheme.IdealSheafData

/-- Canonical closed immersion of the reduction of a scheme fibre. -/
abbrev reductionMap (Y : Scheme.{0}) :=
  (vanishingIdeal (⊤ : TopologicalSpace.Closeds Y)).subschemeι

/-- A single dense affine cell on the reduction suffices. No irreducibility
or triangulation proof has to be passed separately. -/
theorem cells_of_reduction {n : ℕ} (q : Y ⟶ Sp ℂ) [Smooth (reductionMap Y ≫ q)]
    (a : 𝔸(Fin n; Sp ℂ) ⟶ (vanishingIdeal (⊤ : TopologicalSpace.Closeds Y)).subscheme)
    [IsOpenImmersion a] (ha : DenseRange a)
    (w : a ≫ (reductionMap Y ≫ q) = (𝔸(Fin n; Sp ℂ) ↘ Sp ℂ)) : CellCover q := by
  let i (_ : Unit) := reductionMap Y
  let z := ((AffineSpace.anHomeomorph (Fin n) (Sp.pt (.id ℂ))).symm 0).val.support
  have ran : Set.range (i ()) = univ := by
    unfold i reductionMap
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  refine CellCover.mk (W := fun _ : Unit ↦ (vanishingIdeal (⊤ : TopologicalSpace.Closeds Y)).subscheme)
    (n := fun _ ↦ n) i (fun _ ↦ a) (fun _ ↦ ha) (fun _ ↦ w) ?_
    (fun y ↦ ⟨(),by rw [ran]; exact mem_univ y⟩)
  exact Triangulated.of_tree () id (fun _ ↦ 0) ⟨_,mem_range_self (a z)⟩
    (fun _ h ↦ (h (Subsingleton.elim _ _)).elim) (fun _ h ↦ (h (Subsingleton.elim _ _)).elim)
    (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim)
end Cells

section SmoothBase
variable {K : Type} [Field K] {X I : Scheme.{0}} {π : X ⟶ Sp K} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {u : I ⟶ Sp K} {P : Resolution.Model u} {p : P.Y ⟶ X}
    {s : (Sp K).pt ℂ}

/-- At a smooth point of an arbitrary target, any separation of the fibre
would give a bounded two-valued holomorphic function on the isomorphism
open. Intrinsic removal contradicts the density upstairs. Neither an affine
embedding of the target nor normality at the other points is required. -/
theorem connected_at_smooth (hp : P.Resolves i π p) (hd : DenseRange i)
    (x : π.An s) (hx : π.SmoothAt x.val.support) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) := by
  classical
  have := IsQuasiProjective.isSeparated P.π
  let f := p.an (s := s) hp.over
  let R := locus i π s
  obtain ⟨ho,_,hπ,surj,hi,hd'⟩ := analytic_resolution hp s hd
  choose σ hsec using surj
  refine ⟨⟨σ x,hsec x⟩,isPreconnected_closed_iff.mpr ?_⟩
  rintro A B hA hB cover ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hempty
  have dis : Disjoint (f ⁻¹' {x} ∩ A) (f ⁻¹' {x} ∩ B) :=
    disjoint_left.mpr (fun z hz hz' ↦ hempty ⟨z,hz.1,hz.2,hz'.2⟩)
  have hk := hπ.isCompact_preimage (isCompact_singleton (x := x))
  obtain ⟨V,W,hv,hw,hvA,hwB,hvw⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.inter_right hA) (hk.inter_right hB) dis
  obtain ⟨N,hN,hxN,hsub⟩ := shrink_under_closed_map hπ.isClosedMap (hv.union hw)
    (show f ⁻¹' {x} ⊆ V ∪ W from fun z hz ↦
      (cover hz).imp (fun h ↦ hvA ⟨hz,h⟩) (fun h ↦ hwB ⟨hz,h⟩))
  let v (y : P.π.An s) : ℂ := if y ∈ V then 0 else 1
  have left (y) (hy : y ∈ V) : v y = 0 := by simp [v,hy]
  have right (y) (hy : y ∈ W) : v y = 1 := by
    simp [v,show y ∉ V from fun h ↦ disjoint_left.mp hvw h hy]
  have inv (y) (hy : p.an hp.over y ∈ R) : σ (p.an hp.over y) = y :=
    hi (show p.an hp.over (σ (p.an hp.over y)) ∈ R by rwa [hsec]) hy (hsec _)
  obtain ⟨g,hg,hnz,hr⟩ := equation_of_open i.isOpenEmbedding.isOpen_range hd x
  obtain ⟨G,hG,eG⟩ := hol_extension_of_equation (R := R) (u := v ∘ σ) (C := 1)
    (hx.hasDim_an (x := x)) hg hnz hr (by
      filter_upwards [hN.mem_nhds hxN] with z hz hzR
      obtain ⟨r,hreg,er⟩ := inverse_on_open hp s z hzR
      have cs : ContinuousAt σ z := by
        refine hreg.continuousAt.congr ?_
        have e : ∀ᶠ w in 𝓝 z, p.an hp.over (r w) = w := er
        filter_upwards [e,ho.mem_nhds hzR] with w he hw'
        exact hi (show p.an hp.over (r w) ∈ R by rwa [he])
          (show p.an hp.over (σ w) ∈ R by rwa [hsec]) (he.trans (hsec w).symm)
      rcases hsub (show p.an hp.over (σ z) ∈ N by rwa [hsec]) with h | h
      · exact ⟨by simp [left _ h], (show HolAt (fun _ ↦ (0 : ℂ)) z from regAt_const).congr
          ((cs.eventually (hv.eventually_mem h)).mono fun _ ht ↦ (left _ ht).symm)⟩
      · exact ⟨by simp [right _ h], (show HolAt (fun _ ↦ (1 : ℂ)) z from regAt_const).congr
          ((cs.eventually (hw.eventually_mem h)).mono fun _ ht ↦ (right _ ht).symm)⟩)
  have value (y) (hy : f y = x) (c : ℂ) (hc : ∀ᶠ z in 𝓝 y, v z = c) : c = G x := by
    have ht : Tendsto f (𝓝 y) (𝓝 x) := hy ▸ hπ.continuous.continuousAt
    apply tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds (hG.continuousAt.tendsto.comp ht)
    refine (mem_closure_iff_frequently.mp (hd' y)).mp ?_
    filter_upwards [hc,ht.eventually eG] with z hz heq hzR
    exact hz.symm.trans ((congrArg v (inv z hzR)).symm.trans (heq hzR))
  exact zero_ne_one ((value a ha.1 0 ((hv.eventually_mem (hvA ha)).mono left)).trans
    (value b hb.1 1 ((hw.eventually_mem (hwB hb)).mono right)).symm)
end SmoothBase

namespace Prescribed
open Q478.Res.LiftGerm

/-- The space of germs is locally homeomorphic to the base even if the
chosen representatives are defined on disconnected open sets. -/
theorem germ_local {Y E I G : Type} [TopologicalSpace Y] {R : I → Set Y}
    (ro : ∀ i, IsOpen (R i)) (b : I → G → Y → E) :
    IsLocalHomeomorph (Point.base : Point R b → Y) := by
  let f := (Point.base : Point R b → Y)
  have cf : Continuous f := continuous_def.mpr fun _ h ↦
    LiftGerm.open_iff.mpr fun _ _ ↦ h.preimage continuous_subtype_val
  have op : IsOpenMap f := by
    intro O hO
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨i,g,hi,hg⟩ := p.represented
    have eq : sectionAt R b i g ⟨p.base,hi⟩ = p := by
      have he : sectionAt R b i g ⟨p.base,hi⟩ ∈ sheet R b i g := ⟨hi,rfl⟩
      have hp' : p ∈ sheet R b i g := ⟨hi,hg⟩
      exact sheet_inj i g he hp' rfl
    have hx : f p ∈ Subtype.val '' (sectionAt R b i g ⁻¹' O) :=
      ⟨⟨p.base,hi⟩,show sectionAt R b i g ⟨p.base,hi⟩ ∈ O from eq.symm ▸ hp,rfl⟩
    refine mem_of_superset (((ro i).isOpenMap_subtype_val _ (LiftGerm.open_iff.mp hO i g)).mem_nhds hx) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨sectionAt R b i g z,hz,rfl⟩
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun p ↦ ?_
  obtain ⟨i,g,hi,hg⟩ := p.represented
  have ho := sheet_open (b := b) i g (ro i)
  exact ⟨sheet R b i g,ho.mem_nhds ⟨hi,hg⟩,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cf.comp continuous_subtype_val) (fun u v h ↦ Subtype.ext (sheet_inj i g u.property v.property h))
    (op.domRestrict ho)⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {Γ : Type} [Group Γ] [Countable Γ] [MulAction Γ (Flag M)]
    {K : Type} [Field K] {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} {s : (Sp K).pt ℂ}
    {obs : ρ.An s → Set (Flag M)}

/-- The normalized section supplies a single-valued lift on an open
neighbourhood of the entire compact fibre. The fibre may have loops. -/
theorem continue_fixed [Smooth ρ] [T2Space (ρ.An s)]
    (hm : Translates Γ M) (h : Lifts Γ obs) {S : Set (ρ.An s)}
    [LocallyPathConnectedSpace S] (hk : IsCompact S) (hne : S.Nonempty)
    {a : Flag M} (ha : ∀ y ∈ S, FixedNear Γ obs y a) :
    ∃ U : Set (ρ.An s), IsOpen U ∧ S ⊆ U ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L U ∧ ∀ y ∈ U, MulAction.orbit Γ (L y) = obs y := by
  let := smooth_lpc ρ s
  choose R ro ri B hh hq using h
  let b (i : ρ.An s) (g : Γ) (z : ρ.An s) := g • B i z
  have bh (i) (g : Γ) : HorizontalInCharts (b i g) (R i) := translate hm (hh i) g
  have bq (i) (g : Γ) (z) (h : z ∈ R i) : MulAction.orbit Γ (b i g z) = obs z :=
    (MulAction.orbit_smul g _).trans (hq i z h)
  obtain ⟨A,hA⟩ := section_normalized hm hk ro ri bh bq (by simp [b]) ha
  obtain ⟨U,hu,hs,t,ht,he,_⟩ := extend_section (germ_local ro b) hk hne A hA
  let L (y : ρ.An s) := (t y).germ.value
  have rep (y) (hy : y ∈ U) : ∃ i g, y ∈ R i ∧ L =ᶠ[𝓝 y] b i g := by
    obtain ⟨i,g,hyi,hg⟩ := (t y).represented
    refine ⟨i,g,he y hy ▸ hyi,?_⟩
    have ht' := ht.continuousAt (hu.mem_nhds hy)
    have hy' : t y ∈ sheet R b i g := ⟨hyi,hg⟩
    filter_upwards [hu.eventually_mem hy, ht'.eventually ((sheet_open i g (ro i)).eventually_mem hy')]
      with z hz hzg
    exact (congrArg Germ.value hzg.2).trans (congrArg (b i g) (he z hz))
  refine ⟨U,hu,hs,L,?_,?_⟩
  · intro y hy
    obtain ⟨i,g,hyi,hg⟩ := rep y hy
    obtain ⟨m,c,hc',hhor⟩ := bh i g y hyi
    have ht' : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [c.left_inv hc'] using (c.symm_regAt (c.map_source hc')).continuousAt.tendsto
    exact ⟨m,c,hc',hhor.congr ((hg.symm.comp_tendsto ht').fun_comp Flag.fil)⟩
  · intro y hy
    obtain ⟨i,g,hyi,hg⟩ := rep y hy
    rw [hg.self_of_nhds]
    exact bq i g y hyi

variable {X : Scheme.{0}} {π : X ⟶ Sp K}
    {p : Y ⟶ X} {period : π.An s → Set (Flag M)}

/-- A pointwise alternative used on either the original base or the fixed
smooth target. At one point it suffices to normalize by one value. -/
theorem near_fibre [Smooth ρ] [T2Space (ρ.An s)] [IsProjective p] (wp : p ≫ π = ρ)
    (hm : Translates Γ M) (h : Lifts Γ (period ∘ p.an wp)) {x : π.An s}
    (hc : _root_.IsConnected (p.an wp ⁻¹' {x}))
    (hz : VanishingLoops (p.an wp ⁻¹' {x}) ∨ ∃ a, FixedNear Γ period x a) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L (p.an wp ⁻¹' U) ∧
      ∀ y ∈ p.an wp ⁻¹' U, MulAction.orbit Γ (L y) = period (p.an wp y) := by
  have := IsProjective.isProper p
  have := resolution_fibre_lpc p wp x
  have hs := p.isProperMap_an (s := s) wp
  have hk := hs.isCompact_preimage (isCompact_singleton (x := x))
  have claim : ∃ T : Set (ρ.An s), IsOpen T ∧ p.an wp ⁻¹' {x} ⊆ T ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L T ∧ ∀ y ∈ T, MulAction.orbit Γ (L y) = period (p.an wp y) := by
    rcases hz with hv | ⟨a,ha⟩
    · exact continue_fibre hm h hk hc hv
    · exact continue_fixed hm h hk hc.nonempty
        (fun y hy ↦ ha.pull (p.continuous_an wp).continuousAt hy)
  obtain ⟨T,ht,hsub,L,hL,hq⟩ := claim
  obtain ⟨U,ho,hx,hu⟩ := shrink_under_closed_map hs.isClosedMap ht hsub
  exact ⟨U,ho,hx,L,fun y hy ↦ hL y (hu hy),fun y hy ↦ hq y (hu hy)⟩

section Descent
variable [CharZero K] [LocallyOfFiniteType π] {I : Scheme.{0}} {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {r : P.Y ⟶ X} {m : ℕ} {e : π.An s → Cn m}

/-- Choose the continuation argument separately on each exceptional fibre.
Only the original period map is required to have finite fibres. -/
theorem descent_at (hm : Translates Γ M) (hp : P.Resolves i π r) (hd : DenseRange i)
    (he : Ambient e (locus i π s)) (hn : ScalarRemovable e (locus i π s))
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : Lifts Γ (period ∘ r.an hp.over))
    (x : π.An s) (hz : x ∉ locus i π s → CellCover (pullback.snd r x.val.hom) ∨
      ∃ a, FixedNear Γ period x a) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ ∃ B : π.An s → Flag M,
      (∀ z ∈ U, MulAction.orbit Γ (B z) = period z) ∧ (∀ z ∈ U, HolAt B z) ∧
      (∀ {n : ℕ} (φ : Cn n → π.An s) (a : Cn n), HolAt φ a → φ a ∈ U →
        Horizontal (fun w ↦ (B (φ w)).fil) a) ∧
      ∀ d, (U ∩ B ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (U ∩ B ⁻¹' {d}) := by
  have := hp.projective
  have := IsProjective.isProper r
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  have hc := resolution_connected hp hd he.embed.continuous hn
  have hv : VanishingLoops (r.an hp.over ⁻¹' {x}) ∨ ∃ a, FixedNear Γ period x a := by
    by_cases hx : x ∈ locus i π s
    · exact Or.inl (loops_on_open hp hd hx)
    exact (hz hx).imp_left (vanishing_of_cells hp.over x)
  obtain ⟨U,ho,hx,L,hL,hq⟩ := near_fibre hp.over hm hl (hc x) hv
  obtain ⟨B,_,proj,cont,_,hor,fin⟩ := exists_period_descent hp.over ho hL
    (fun z _ ↦ (hc z).isPreconnected) period (MulAction.orbit Γ) (fun {z} h ↦ hq z h)
    (fun z _ ↦ orbit_fibre Γ (period z)) (fun d ↦ (hf d).subset inter_subset_right)
  refine ⟨U,ho,hx,B,fun _ hy ↦ proj hy,?_,hor,fin⟩
  intro z hzu
  refine flag_hol_of_removable he (analytic_resolution hp s hd).2.1 hn ho cont ?_ hzu
  intro n φ a hφ ha _
  apply flag_horizontal_hol (F := B ∘ φ)
  filter_upwards [hφ.eventually, hφ.continuousAt.eventually (ho.eventually_mem ha)] with w hw hw'
  exact hor φ w hw hw'
end Descent

section Transfer
variable {I : Scheme.{0}} {i : I ⟶ X} [IsOpenImmersion i] {u : I ⟶ Sp K}
    {P : Resolution.Model u} {r : P.Y ⟶ X}

omit [Countable Γ] [FiniteDimensional ℂ V] in
/-- Pulling back the supplied atlas does not require a submersion. -/
theorem Lifts.pull [Smooth ρ] (p : Y ⟶ X) (wp : p ≫ π = ρ) (h : Lifts Γ period) :
    Lifts Γ (period ∘ p.an wp) := by
  intro y
  obtain ⟨U,hu,hy,B,hh,he⟩ := h (p.an wp y)
  refine ⟨_,hu.preimage (p.continuous_an wp),hy,B ∘ p.an wp,?_,fun _ h ↦ he _ h⟩
  intro z hz
  obtain ⟨d,hd⟩ := (ρ.smoothAt z.val.support).hasDim_an (x := z)
  let ψ := p.an (s := s) wp ∘ d.symm
  have hψ : HolAt ψ (d z) := (p.regAt_an wp _).comp (d.symm_regAt (d.map_source hd))
  have e : ψ (d z) = p.an wp z := congrArg (p.an wp) (d.left_inv hd)
  obtain ⟨_,c,hc,hor⟩ := hh (ψ (d z)) (by rw [e]; exact hz)
  refine ⟨_,d,hd,?_⟩
  apply (hor.comp (φ := c ∘ ψ) (z := d z) ((c.regAt hc).comp hψ).analyticAt).congr
  filter_upwards [hψ.continuousAt.eventually (c.eventually_left_inv hc)] with t ht
  exact congrArg (fun y ↦ (B y).fil) ht

/-- Descent to a smooth model at the transfer step in §6. The lifted period
can have arbitrarily large fibres both before and after this step. -/
theorem transfer [CharZero K] [Smooth π] (hp : P.Resolves i π r) (hd : DenseRange i)
    (hm : Translates Γ M) (hl : Lifts Γ (period ∘ r.an hp.over))
    (ht : ∀ x ∉ locus i π s, CellCover (pullback.snd r x.val.hom) ∨
      ∃ a, FixedNear Γ period x a) : Lifts Γ period := by
  have := hp.projective
  have := IsProjective.isProper r
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  have hc (x : π.An s) := connected_at_smooth hp hd x (π.smoothAt _)
  intro x
  have hv : VanishingLoops (r.an hp.over ⁻¹' {x}) ∨ ∃ a, FixedNear Γ period x a := by
    by_cases hx : x ∈ locus i π s
    · exact Or.inl (loops_on_open hp hd hx)
    exact (ht x hx).imp_left (vanishing_of_cells hp.over x)
  obtain ⟨U,ho,hx,L,hL,hq⟩ := near_fibre hp.over hm hl (hc x) hv
  have cnt (z) (hz : z ∈ U) : (L '' (r.an hp.over ⁻¹' {z})).Countable := by
    apply (orbit_fibre Γ (period z)).mono
    rintro _ ⟨w,hw,rfl⟩
    change r.an hp.over w = z at hw
    subst z
    exact hq w hz
  obtain ⟨B,he,_,_,hor,_⟩ := exists_horizontal_descent hp.over ho hL
    (fun z _ ↦ (hc z).isPreconnected) cnt
  refine ⟨U,ho,hx,B,?_,?_⟩
  · intro z hz
    obtain ⟨c,hc'⟩ := (π.smoothAt z.val.support).hasDim_an (x := z)
    exact ⟨_,c,hc',hor c.symm (c z) (c.symm_regAt (c.map_source hc')) (by rwa [c.left_inv hc'])⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := (r.mem_range_an hp.over z).mpr (r.surjective _)
    exact (congrArg (MulAction.orbit Γ) (he (show w ∈ r.an hp.over ⁻¹' U from hz))).trans (hq _ hz)
end Transfer
end Prescribed

namespace Pure
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}

/-- The stabilizer test survives forgetting the subtype without enlarging Γ. -/
theorem fixed_flags {T : Type} [TopologicalSpace T] {x : T} {q : T → Set (D.Domain b)}
    {a : D.Domain b} (hΓ : Γ ≤ realIsometries D.Q)
    (h : letI := D.domainAction b Γ hΓ; Prescribed.FixedNear Γ q x a) :
    letI := D.flagAction b Γ hΓ
    Prescribed.FixedNear Γ (fun t ↦ Subtype.val '' q t) x a.val := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  refine ⟨mem_image_of_mem _ h.1,fun g hg ↦ ?_⟩
  filter_upwards [h.2 g (Subtype.ext hg)] with t ht
  rintro _ ⟨u,hu,rfl⟩
  exact congrArg Subtype.val (ht u hu)

variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A} {I : Scheme.{0}}
    {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {m : ℕ} {e : J.reduced.obj.ratPt → Cn m} {period : J.obj.ratPt → Set (D.Domain b)}

/-- The only tests on exceptional fibres are a scheme-theoretic incidence
calculation or trivial stabilizer action on nearby period values. No fundamental
group comparison is an input, and every chart projects to the original period. -/
theorem localCharts_of_tests [Countable Γ]
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hl : AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (he : Ambient e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (hn : ScalarRemovable e (locus i J.reduced.obj.π (Sp.pt (.id ℂ))))
    (ht : letI := D.domainAction b Γ hΓ
          ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), CellCover (pullback.snd p x.val.hom) ∨
            ∃ a, Prescribed.FixedNear Γ (period ∘ J.objPoints) x a) :
    ∃ L : D.Lifts.{0} b Γ hΓ J.reduced, Projects (J := J) period L := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let q (x : J.reduced.obj.ratPt) := Subtype.val '' period (J.objPoints x)
  have fin (d : Set (Flag (D.model b))) : (q ⁻¹' {d}).Finite := by
    apply ((hf (Subtype.val ⁻¹' d)).preimage J.objPoints.injective.injOn).subset
    intro x hx
    change period (J.objPoints x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (J.objPoints x) = d at hx
    rw [← hx, Set.preimage_image_eq _ Subtype.val_injective]
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have hz (x : J.reduced.obj.ratPt) (hx : x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ))) :
      CellCover (pullback.snd p x.val.hom) ∨ ∃ a, Prescribed.FixedNear Γ q x a := by
    rcases ht x hx with h | ⟨a,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a.val,fixed_flags hΓ h⟩
  choose U ho hx B proj hol hor disc using fun x ↦
    Prescribed.descent_at (period := q) hm hp hd he hn fin hl.flags x (hz x)
  have pure (i) (x : U i) : D.Pure b (B i x.val).fil := by
    have mem : B i x.val ∈ q x.val := by
      rw [← proj i x.val x.property]
      exact MulAction.mem_orbit_self _
    obtain ⟨F,_,eq⟩ := mem
    rw [← eq]
    exact F.property
  let v (i) (x : U i) : D.Domain b := ⟨B i x.val,pure i x⟩
  have eq (i) (x : U i) : MulAction.orbit Γ (v i x) = period (J.objPoints x.val) := by
    apply Subtype.val_injective.image_injective
    rw [forget_orbit D b Γ hΓ]
    exact proj i _ x.property
  refine ⟨{ Index := J.reduced.obj.ratPt, dom := U, isOpen := ho, cover := fun x ↦ ⟨x,hx x⟩,
            val := v, hol := ?_, discrete := ?_, transverse := ?_, orbits := ?_ },eq⟩
  · exact fun i x ↦ regAt_subtype.mpr ((hol i _ x.property).comp regAt_subtype_val)
  · intro i
    apply (discrete_fibres_iff_isolated _).mpr
    intro x
    obtain ⟨O,hopen,heq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (disc i (B i x.val)).2 x.val ⟨x.property,rfl⟩
    have hxO : x.val ∈ O := (show x.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) by rw [heq]; exact rfl).1
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hopen.eventually_mem hxO)] with y hy hxy
    apply Subtype.ext
    exact show y.val ∈ ({x.val} : Set J.reduced.obj.ratPt) from heq ▸
      (show y.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) from ⟨hy,y.property,congrArg Subtype.val hxy⟩)
  · intro i Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    have hhor := (horizontal_iff_griffiths ((hol i _ hu).comp hφ)).mp (hor i _ _ hφ hu)
    refine ⟨_,c,hc,?_⟩
    intro u k t ht hm'
    change fderiv ℂ t (c y) u ∈ (B i (j y)).fil (k-1)
    have hd' := hhor u k t ht (hm'.mono fun _ hw ↦ hw.choose_spec)
    simpa only [Function.comp_apply,c.left_inv hc] using hd'
  · intro i j r hi hj
    rw [eq,eq,J.objPoints_source,J.objPoints_target]
    exact ha (J.arrPoints r)

end Pure
#print axioms Pure.localCharts_of_tests
#print axioms connected_at_smooth
#print axioms Prescribed.transfer
#print axioms Prescribed.descent_at
#print axioms Prescribed.near_fibre
#print axioms vanishing_of_cells
#print axioms cells_of_reduction
end Positive.TheoremSix
end
