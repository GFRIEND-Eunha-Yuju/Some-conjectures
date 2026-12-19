import ResolutionCover
import ResolutionGerms

/-!
# Pointed descent through a resolution (§6)

For transfer to the fixed resolution, one needs local horizontal representatives even
when the pulled-back period map has infinite fibres. Only the action of fibre loops
on one chosen germ enters the covering-space lifting criterion. Keep the germ in the
conclusion, so that continuation retains a prescribed branch even at a stabilizer.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Q478.Res.Glue.FibreNerve Positive.ResolutionAnalytic

namespace Positive.ResolutionGerms

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {K : Type} [Field K] {X R : Scheme.{0}} {π : X ⟶ Sp K} {ρ : R ⟶ Sp K}
  {s : (Sp K).pt ℂ} {p : R ⟶ X} {period : π.An s → Set (Fil V)}
  {x : π.An s} {N : Set (π.An s)}

/-- The part of descent used for transfer to another resolution, before imposing
finiteness of the original period map. -/
structure HorizontalRepresentative (period : π.An s → Set (Fil V)) (U : Set (π.An s))
    (B : π.An s → Flag M) : Prop where
  projects : ∀ b ∈ U, M.orbit (B b).fil = period b
  continuousOn : ContinuousOn B U
  holomorphic : ResolutionTest.PlotHolomorphic B U
  lifts : ∀ {m : ℕ} (φ : Cn m → π.An s) (a : Cn m), HolAt φ a → φ a ∈ U →
    M.Lifts (period ∘ φ) (fun z ↦ (B (φ z)).fil) a

/-- Finite fibres are only needed for the last field of `Descended`. It even
suffices to check the period fibres over orbits represented by positive flags. -/
theorem HorizontalRepresentative.descended [T1Space (π.An s)] {U : Set (π.An s)}
    {B : π.An s → Flag M} (h : HorizontalRepresentative period U B)
    (hf : ∀ d : Flag M, (U ∩ period ⁻¹' {M.orbit d.fil}).Finite) : Descended period U B := by
  refine ⟨h.projects, h.continuousOn, h.holomorphic, h.lifts, fun d ↦ ?_⟩
  have fin : (U ∩ B ⁻¹' {d}).Finite := by
    apply (hf d).subset
    rintro b ⟨hb, hd⟩
    exact ⟨hb, (h.projects b hb).symm.trans (congrArg (fun D : Flag M ↦ M.orbit D.fil) hd)⟩
  exact ⟨fin, fin.isDiscrete⟩

variable [CharZero K] [LocallyOfFiniteType π] [T2Space (ρ.An s)] [Surjective p]

/-- A fibre loop may be nontrivial in the resolution. It suffices for its class to
come from a loop based at `d` in the covering of horizontal flag germs. -/
theorem exists_pointed_lift_of_range_le [IsProper p] (wp : p ≫ π = ρ)
    [LocallyPathConnectedSpace ↥(p.an wp ⁻¹' {x})]
    (h : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (a : ↥(p.an wp ⁻¹' {x})) (d : FlagGerm M (period ∘ p.an wp)) (hd : d.base = a.val)
    (loops : (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p.an wp ⁻¹' {x}), ρ.An s)) a).range ≤
      (FundamentalGroup.mapOfEq ⟨_, h.covering.continuous⟩ hd).range) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      HorizontalRepresentative period U B ∧
      ∀ (i : Patch M (period ∘ p.an wp)) (g : Marking M), d ∈ LiftGerm.sheet _ _ i g →
        B ∘ p.an wp =ᶠ[𝓝 a.val] i.branch g := by
  let F := p.an wp ⁻¹' {x}
  let : ConnectedSpace F := isConnected_iff_connectedSpace.mp
    ⟨⟨a.val, a.property⟩, hc x (mem_of_mem_nhds hn)⟩
  let : PathConnectedSpace F := PathConnectedSpace.of_locallyPathConnectedSpace
  let j : C(F, ρ.An s) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨A, ⟨ha, he⟩, _⟩ := h.covering.existsUnique_continuousMap_lifts_of_range_le
    (f := j) (a₀ := a) (e₀ := d) hd loops
  have hp := p.isProperMap_an (s := s) wp
  obtain ⟨T, ht, hs, L, hh, hq, hA⟩ := h.continue_section (hp.isCompact_preimage
    isCompact_singleton) ⟨a.val, a.property⟩ A (fun w ↦ congrFun he w)
  obtain ⟨W, hw, hx, hsub⟩ := shrink_under_closed_map hp.isClosedMap ht hs
  let U := W ∩ interior N
  have ho : IsOpen U := hw.inter isOpen_interior
  have hu : U ⊆ N := inter_subset_right.trans interior_subset
  have hxu : x ∈ U := ⟨hx, mem_interior_iff_mem_nhds.mpr hn⟩
  have sub : p.an wp ⁻¹' U ⊆ T := (preimage_mono inter_subset_left).trans hsub
  have small (b) (hb : b ∈ U) : (L '' (p.an wp ⁻¹' {b})).Countable := by
    apply (countable_orbit_fibre M (period b)).mono
    rintro _ ⟨y, hy, rfl⟩
    change p.an wp y = b at hy
    subst b
    exact hq y (sub hb)
  obtain ⟨B, hb, hcont, hhol, hhor, _⟩ := exists_horizontal_descent wp ho
    (G := L) (fun z hz ↦ hh z (sub hz)) (fun b hbu ↦ hc b (hu hbu)) small
  have proj (b) (hbu : b ∈ U) : M.orbit (B b).fil = period b := by
    obtain ⟨y, rfl⟩ := (p.mem_range_an wp b).mpr (p.surjective _)
    exact (congrArg (fun D : Flag M ↦ M.orbit D.fil) (hb (show y ∈ p.an wp ⁻¹' U from hbu))).trans
      (hq y (sub hbu))
  refine ⟨U, ho, hxu, hu, B, ⟨proj, hcont, hhol, ?_⟩, ?_⟩
  · intro m φ z hφ hz
    filter_upwards [hφ.eventually, hφ.continuousAt.eventually (ho.eventually_mem hz)] with w hw' hwu
    exact ⟨(B (φ w)).pos, hhor φ w hw' hwu, (proj _ hwu).symm⟩
  · intro i g hg
    have hau : a.val ∈ p.an wp ⁻¹' U := (preimage_mono (singleton_subset_iff.mpr hxu)) a.property
    exact EventuallyEq.trans (((ho.preimage hp.continuous).eventually_mem hau).mono
      fun _ hz ↦ hb hz) (hA a i g (ha.symm ▸ hg))

/-- Recover all fields of `Descended` under the pointed loop condition. Closedness
and surjectivity supply separation downstairs. The initial branch is preserved. -/
theorem exists_pointed_period_germ [IsProper p] (wp : p ≫ π = ρ)
    [LocallyPathConnectedSpace ↥(p.an wp ⁻¹' {x})]
    (h : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hf : ∀ D : Flag M, (N ∩ period ⁻¹' {M.orbit D.fil}).Finite)
    (a : ↥(p.an wp ⁻¹' {x})) (d : FlagGerm M (period ∘ p.an wp)) (hd : d.base = a.val)
    (loops : (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p.an wp ⁻¹' {x}), ρ.An s)) a).range ≤
      (FundamentalGroup.mapOfEq ⟨_, h.covering.continuous⟩ hd).range) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      Descended period U B ∧
      ∀ (i : Patch M (period ∘ p.an wp)) (g : Marking M), d ∈ LiftGerm.sheet _ _ i g →
        B ∘ p.an wp =ᶠ[𝓝 a.val] i.branch g := by
  obtain ⟨U, ho, hx, hu, B, hb, he⟩ := exists_pointed_lift_of_range_le wp h hn hc a d hd loops
  have : T1Space (π.An s) := by
    constructor
    intro b
    obtain ⟨y, rfl⟩ := (p.mem_range_an wp b).mpr (p.surjective _)
    simpa only [image_singleton] using
      (p.isProperMap_an (s := s) wp).isClosedMap _ (isClosed_singleton (x := y))
  exact ⟨U, ho, hx, hu, B, hb.descended (fun D ↦ (hf D).subset (inter_subset_inter_left _ hu)), he⟩

/-- The vanishing criterion also works when the original period map has infinite
fibres. The basepoint and initial marking are supplied by the loop test and a patch. -/
theorem exists_representative_of_vanishing [IsProjective p] (wp : p ≫ π = ρ)
    (h : LocalLifts M (period ∘ p.an wp)) (hn : N ∈ 𝓝 x)
    (hc : ∀ b ∈ N, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hz : VanishingLoops (p.an wp ⁻¹' {x})) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      HorizontalRepresentative period U B := by
  have := IsProjective.isProper p
  have := resolution_fibre_lpc p wp x
  obtain ⟨a, ha⟩ := hz
  obtain ⟨i, hi, _⟩ := h.patch a.val univ_mem
  let d : FlagGerm M (period ∘ p.an wp) := LiftGerm.sectionAt _ _ i 1 ⟨a.val, hi⟩
  obtain ⟨U, ho, hx, hu, B, hb, _⟩ := exists_pointed_lift_of_range_le wp h hn hc a d rfl (by
    rintro _ ⟨γ, rfl⟩
    rw [ha γ]
    exact Subgroup.one_mem _)
  exact ⟨U, ho, hx, hu, B, hb⟩

omit [FiniteDimensional ℂ V] [CharZero K] [T2Space (ρ.An s)] in
/-- The nerve calculation can use the charts already present in `LocalLifts`.
No global choice of dimension or manifold structure is needed. -/
theorem LocalLifts.vanishing_of_covered {obs : ρ.An s → Set (Fil V)}
    (h : LocalLifts M obs) {S : Set (ρ.An s)} (cov : Covered S) (ne : S.Nonempty) :
    VanishingLoops S := by
  obtain ⟨f, pieces, filled, cover⟩ := cov
  refine filled.vanishing ?_ pieces ne cover
  intro y
  obtain ⟨n, c, hy, _⟩ := h y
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

/-- On a smooth target a representative tested on plots supplies an actual
`Model.Lifts` germ in the inverse chart, including over the exceptional locus. -/
theorem LocalLifts.transfer_of_vanishing [IsProjective p] [Smooth π] (wp : p ≫ π = ρ)
    (h : LocalLifts M (period ∘ p.an wp))
    (hc : ∀ b : π.An s, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hz : ∀ b : π.An s, VanishingLoops (p.an wp ⁻¹' {b})) : LocalLifts M period := by
  intro b
  obtain ⟨U, _, hu, _, B, hb⟩ := exists_representative_of_vanishing wp h univ_mem
    (fun x _ ↦ hc x) (hz b)
  obtain ⟨c, hbc⟩ := (π.smoothAt b.val.support).hasDim_an (x := b)
  exact ⟨_, c, hbc, _, hb.lifts c.symm (c b) (c.symm_regAt (c.map_source hbc))
    (by rwa [c.left_inv hbc])⟩

/-- Algebraic incidence data alone discharge both fibre conditions for transfer.
In particular there is no finite-fibre assumption on the composite period map. -/
theorem LocalLifts.transfer_of_cellCover [IsProjective p] [Smooth π] (wp : p ≫ π = ρ)
    (h : LocalLifts M (period ∘ p.an wp))
    (cells : ∀ b : π.An s, CellCover (Limits.pullback.snd p b.val.hom)) :
    LocalLifts M period := by
  apply LocalLifts.transfer_of_vanishing wp h
  · intro b
    exact (isConnected_iff_connectedSpace.mpr
      ((cells b).intrinsic p wp b).connectedSpace).isPreconnected
  · intro b
    exact h.vanishing_of_covered ((cells b).fibre p wp b)
      (isConnected_iff_connectedSpace.mpr ((cells b).intrinsic p wp b).connectedSpace).nonempty

end Positive.ResolutionGerms

open OAI.NumberTheory.Transcendence

namespace Positive.ResolutionGerms

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}
  {K : Type} [Field K] {X Y Z U : Scheme.{0}} {s : (Sp K).pt ℂ}
  {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K} {period : π.An s → Set (Fil V)}

/-- Pull the raw flag germs to a smooth source. The chart change need only be
holomorphic and may have arbitrary rank at an exceptional point. -/
theorem LocalLifts.pull_along [Smooth ρ] (p : Y ⟶ X) (wp : p ≫ π = ρ)
    (h : LocalLifts M period) : LocalLifts M (period ∘ p.an wp) := by
  intro y
  obtain ⟨d, hd⟩ := (ρ.smoothAt y.val.support).hasDim_an (x := y)
  obtain ⟨n, c, hc, f, hf⟩ := h (p.an wp y)
  let ψ := p.an (s := s) wp ∘ d.symm
  have hψ : HolAt ψ (d y) := (p.regAt_an wp _).comp (d.symm_regAt (d.map_source hd))
  have he : ψ (d y) = p.an wp y := congrArg (p.an wp) (d.left_inv hd)
  have hs : ψ (d y) ∈ c.source := he.symm ▸ hc
  have ha := ((c.regAt hs).comp hψ).analyticAt
  have hl : M.Lifts (period ∘ c.symm) f ((c ∘ ψ) (d y)) := by
    rwa [Function.comp_apply, he]
  refine ⟨_, d, hd, f ∘ (c ∘ ψ), ?_⟩
  filter_upwards [HorizontalDescent.lifts_comp ha hl,
    hψ.continuousAt.eventually (c.eventually_left_inv hs)] with z hz heq
  exact ⟨hz.1, hz.2.1, (congrArg period heq.symm).trans hz.2.2⟩

variable [FiniteDimensional ℂ V] [CharZero K]

/-- Transfer across the common resolution of §6. Only fibres over the complement
of the common isomorphism open on the fixed smooth target need certificates. -/
theorem LocalLifts.transfer_across_common {i : U ⟶ X} {p : Y ⟶ X} {q : Z ⟶ X}
    {j : U ⟶ Y} {l : U ⟶ Z} [IsOpenImmersion l] [Smooth (q ≫ π)]
    {D : Resolution.Model (i ≫ π)} {a : D.Y ⟶ Y} {b : D.Y ⟶ Z}
    (c : Common i π p q j l D a b)
    (h : LocalLifts M (period ∘ p.an (π' := π) rfl))
    (cells : ∀ z ∉ locus l (q ≫ π) s, CellCover (Limits.pullback.snd b z.val.hom)) :
    LocalLifts M (period ∘ q.an (π' := π) rfl) := by
  have := c.right.projective
  have := c.onto_right
  have := IsQuasiProjective.isSeparated D.π
  have he : p.an (π' := π) rfl ∘ a.an (s := s) c.left.over =
      q.an (π' := π) rfl ∘ b.an c.right.over := funext c.square
  have hD := h.pull_along a c.left.over
  rw [Function.comp_assoc, he, ← Function.comp_assoc] at hD
  have hl : DenseRange l := by
    rw [← c.right.comm]
    exact b.surjective.denseRange.comp D.dense b.continuous
  obtain ⟨_, _, _, _, inj, _⟩ := analytic_resolution c.right s hl
  apply LocalLifts.transfer_of_vanishing c.right.over hD
  · intro z
    by_cases hz : z ∈ locus l (q ≫ π) s
    · have single : (b.an c.right.over ⁻¹' {z}).Subsingleton := by
        have hinj := inj.mono (preimage_mono (singleton_subset_iff.mpr hz))
        exact fun _ hu _ hv ↦ hinj hu hv (subsingleton_singleton hu hv)
      exact single.isPreconnected
    · exact (isConnected_iff_connectedSpace.mpr
        ((cells z hz).intrinsic b c.right.over z).connectedSpace).isPreconnected
  · intro z
    by_cases hz : z ∈ locus l (q ≫ π) s
    · exact loops_on_open c.right hl hz
    · exact hD.vanishing_of_covered ((cells z hz).fibre b c.right.over z)
        (isConnected_iff_connectedSpace.mpr
          ((cells z hz).intrinsic b c.right.over z).connectedSpace).nonempty

end Positive.ResolutionGerms
