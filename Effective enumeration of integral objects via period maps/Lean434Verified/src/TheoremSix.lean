import FlagIsometry
import NormalComponent
import ChartFiniteType
import ResolutionArrows
import AbsoluteAtlas
import ReducedGerms
import ChartEnumeration
import RelativeStep

/-!
# Theorem 6.1, resolution branches and the effective enumeration interface

The comparison used in the klt proof is a separate input on exceptional fibres.
In the isolated case the finite-fibre assertion is on the isomorphism open.
Throughout, the modification used for rank and for arrow comparisons is the same.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.ResolutionGerms
open Positive.ResolutionFinite Positive.ResolutionArrows

namespace Positive.TheoremSix
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A E X Y R : Scheme.{0}} {π : A ⟶ Sp K} {s : (Sp K).pt ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {period : π.An s → Set (Fil V)}

/-- The single-valued representatives are tested on all smooth plots. -/
def AtlasLifts (M : Model V) (period : π.An s → Set (Fil V)) : Prop :=
  ∀ x, ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ ∃ B : π.An s → Flag M, Descended period U B

/-- The two consequences used from the klt comparison. Injectivity is needed
at one basepoint per exceptional fibre, with no hypothesis on ordinary fibres. -/
def ExceptionalComparison {I : Scheme.{0}} (i : I ⟶ A) {ρ : Y ⟶ Sp K}
    {p : Y ⟶ A} (w : p ≫ π = ρ) (s : (Sp K).pt ℂ) : Prop :=
  ∀ x ∉ locus i π s, ConnectedSpace ↥(pullback p x.val.hom) ∧
    ∃ y : ↥(p.an w ⁻¹' {x}), Function.Injective
      (FundamentalGroup.map (⟨p.an w, p.continuous_an w⟩ : C(ρ.An s, π.An s)) y.val)

/-- Descent, starting with the horizontal germs upstairs. -/
theorem klt_descent [CharZero K] [LocallyOfFiniteType π]
    {I : Scheme.{0}} {i : I ⟶ A} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ A} (hp : P.Resolves i π p)
    (hd : DenseRange i) (cmp : ExceptionalComparison i hp.over s)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : LocalLifts M (period ∘ p.an hp.over)) :
    AtlasLifts M period := by
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  obtain ⟨_, _, _, _, hi, _⟩ := analytic_resolution hp s hd
  have hc (x : π.An s) : _root_.IsPreconnected (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · have single : (p.an hp.over ⁻¹' {x}).Subsingleton := by
        have hinj := hi.mono (preimage_mono (singleton_subset_iff.mpr hx))
        exact fun _ hu _ hv ↦ hinj hu hv (subsingleton_singleton hu hv)
      exact single.isPreconnected
    exact ((FibreNerve.connected_fibre_iff p hp.over x).mpr (cmp x hx).1).isPreconnected
  intro x
  have hz : VanishingLoops (p.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · exact loops_on_open hp hd hx
    obtain ⟨y, hy⟩ := (cmp x hx).2
    exact vanishing_of_injective (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) y hy
  obtain ⟨U, ho, hx, _, B, hb⟩ := exists_period_germ hp.over hl univ_mem
    (fun z _ ↦ hc z) (fun d ↦ (hf d).subset inter_subset_right) hz
  exact ⟨U, ho, hx, B, hb⟩

/-- This pullback does not require the image to meet the smooth atlas. -/
theorem AtlasLifts.pull {σ : X ⟶ Sp K} [Smooth σ] (h : AtlasLifts M period)
    (f : X ⟶ A) (w : f ≫ π = σ) : LocalLifts M (period ∘ f.an w) := by
  intro z
  obtain ⟨d, hd⟩ := (σ.smoothAt z.val.support).hasDim_an (x := z)
  obtain ⟨U, _, hu, B, hb⟩ := h (f.an w z)
  let φ := f.an (s := s) w ∘ d.symm
  have hol : HolAt φ (d z) := (f.regAt_an w _).comp (d.symm_regAt (d.map_source hd))
  exact ⟨_, d, hd, _, hb.lifts φ (d z) hol (by simp only [φ, Function.comp_apply, d.left_inv hd]; exact hu)⟩

/-- A selected projective resolution and its actual observed period map. -/
structure Node (M : Model V) (period : π.An s → Set (Fil V)) (j : X ⟶ A) where
  U : X.Opens
  N : Resolution.Model (U.ι ≫ j ≫ π)
  q : N.Y ⟶ X
  resolves : N.Resolves U.ι (j ≫ π) q
  dense : DenseRange U.ι
  onto : Surjective q
  generic : GenericPeriod M (period ∘ j.an (π' := π) rfl ∘ q.an resolves.over)
    (q.an resolves.over ⁻¹' locus U.ι (j ≫ π) s)

variable [CharZero K] [LocallyOfFinitePresentation π]

/-- The descent route works also for a node contained in the singular locus. -/
theorem klt_node [IsQuasiProjective π] (h : AtlasLifts M period)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X] :
    ∃ n : Node M period j, n.U = (j ≫ π).smoothLocus := by
  have : LocallyOfFinitePresentation (j ≫ π) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let U := (j ≫ π).smoothLocus
  have hd : DenseRange U.ι := by
    rw [DenseRange, U.range_ι]
    exact (j ≫ π).dense_smoothLocus_of_perfectField
  have hs : Smooth (U.ι ≫ j ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.isQuasiProjective j
  obtain ⟨N, q, hq, hsur⟩ := resolve_open U.ι (j ≫ π) hs hd
  have w : (q ≫ j) ≫ π = N.π := by rw [Category.assoc, hq.over]
  have he : (q ≫ j).an (s := s) w = j.an (π' := π) rfl ∘ q.an hq.over := by
    funext x
    apply Subtype.ext
    exact Scheme.pt.pt_comp _ _ _
  have hl := h.pull (q ≫ j) w
  rw [he] at hl
  obtain ⟨ho, hw, hF⟩ := finite_period_on_node j hq hd period hf
  exact ⟨⟨U, N, q, hq, hd, hsur, hl, ho, hw, hF⟩, rfl⟩


omit [FiniteDimensional ℂ V] in
/-- The isolated route records both the precise open and the factorization
through the given resolution, retaining the lift even over exceptional points. -/
theorem isolated [NoetherianSpace A]
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A}
    (hp : P.Resolves π.smoothLocus.ι π p)
    (hsing : topologicalKrullDim ↥((π.smoothLocus : Set A)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : LocalLifts M (period ∘ p.an hp.over))
    (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X] (hdim : 0 < topologicalKrullDim X) :
    ∃ n : Node M period j, (n.U : Set X) = {x | (j ≫ π).SmoothAt x ∧ j x ∈ π.smoothLocus} ∧
      ∃ b : n.N.Y ⟶ P.Y, b ≫ p = n.q ≫ j := by
  obtain ⟨U, N, q, b, hq, he, hd, hsur, comm, hg⟩ := isolated_node j hp hdim
    (finite_singular_of_dim_le_zero π hsing) hf hl
  exact ⟨⟨U, N, q, hq, hd, hsur, hg⟩, he, b, comm⟩

/-- A single rank open for the chosen resolution. -/
def Node.Ranked {j : X ⟶ A} (n : Node M period j) : Prop :=
  let o := period ∘ j.an (π' := π) rfl ∘ n.q.an n.resolves.over
  let W := n.q.an n.resolves.over ⁻¹' locus n.U.ι (j ≫ π) s
  ∃ D : Set (n.N.π.An s), D.Nonempty ∧ IsOpen D ∧ Dense D ∧ D ⊆ W ∧
    ∀ y ∈ D, ∃ (m : ℕ) (c : Chart (n.N.π.An s) (Cn m)), y ∈ c.source ∧
      ∃ f : Cn m → Fil V, M.Lifts (o ∘ c.symm) f (c y) ∧ invisible f (c y) = ⊥

omit [CharZero K] [LocallyOfFinitePresentation π] in
theorem Node.ranked {j : X ⟶ A} [Nonempty X] (n : Node M period j) : n.Ranked := by
  obtain ⟨D, ho, hD, hw, hr⟩ := n.generic.full_rank_open
  have := n.onto
  have : Nonempty n.N.Y := n.q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType n.N.π
  have : Nonempty (n.N.π.An s) := (n.N.π.denseRange_anSupport s).nonempty
  exact ⟨D, hD.nonempty, ho, hD, hw, hr⟩

/-- Comparison along every étale span above an original arrow, on the very
models used to witness full rank. No global arrow cocycle is asserted here. -/
def Across (α β : E ⟶ A) {j : X ⟶ A} {l : Y ⟶ A}
    (n : Node M period j) (m : Node M period l) : Prop :=
  ∀ {R : Scheme.{0}} (a : R ⟶ X) [Etale a] (b : R ⟶ Y) [Etale b]
    [IsQuasiProjective (a ≫ j ≫ π)] (r : R ⟶ E), a ≫ j = r ≫ α → b ≫ l = r ≫ β →
    HasResolvedArrows M period n.resolves m.resolves a b

omit [LocallyOfFinitePresentation π] in
theorem across {α β : E ⟶ A} {ε : E ⟶ Sp K}
    (hα : α ≫ π = ε) (hβ : β ≫ π = ε)
    (hinv : ∀ e : ε.An s, period (α.an hα e) = period (β.an hβ e))
    {j : X ⟶ A} {l : Y ⟶ A} (n : Node M period j) (m : Node M period l) : Across α β n m := by
  intro R a _ b _ _ r ha hb
  exact resolved_transitions hα hβ hinv n.resolves m.resolves n.dense m.dense
    n.generic.lifts m.generic.lifts a b r ha hb


/-- Use the descent argument on arbitrary dense resolution opens. The isolated
route needs the fixed model over the smooth locus. -/
inductive Route (M : Model V) (period : π.An s → Set (Fil V)) : Prop where
  | klt {I : Scheme.{0}} (i : I ⟶ A) [IsOpenImmersion i] (hd : DenseRange i)
      {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ A} (hp : P.Resolves i π p)
      (hl : LocalLifts M (period ∘ p.an hp.over)) (comparison : ExceptionalComparison i hp.over s)
  | isolated {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A}
      (hp : P.Resolves π.smoothLocus.ι π p) (hl : LocalLifts M (period ∘ p.an hp.over))
      (dim : topologicalKrullDim ↥((π.smoothLocus : Set A)ᶜ) ≤ 0)

/-- Optional change of fixed resolution. The comparison space itself is
constructed. Only the exceptional fibres of the right map require cell data. -/
theorem isolated_transfer [IsQuasiProjective π] [AlgebraicGeometry.IsReduced A]
    {P Q : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A} {q : Q.Y ⟶ A}
    (hp : P.Resolves π.smoothLocus.ι π p) (hq : Q.Resolves π.smoothLocus.ι π q)
    (hl : LocalLifts M (period ∘ p.an hp.over))
    (cells : ∀ (D : Resolution.Model (π.smoothLocus.ι ≫ π)) (a : D.Y ⟶ P.Y) (b : D.Y ⟶ Q.Y),
      Common π.smoothLocus.ι π p q P.j Q.j D a b → ∀ z ∉ locus Q.j (q ≫ π) s,
        FibreNerve.CellCover (pullback.snd b z.val.hom)) :
    LocalLifts M (period ∘ q.an hq.over) := by
  have hd : DenseRange π.smoothLocus.ι := by
    rw [DenseRange, π.smoothLocus.range_ι]
    exact π.dense_smoothLocus_of_perfectField
  obtain ⟨D, a, b, c⟩ := common_models hd hp hq
  have : Smooth (q ≫ π) := by rw [hq.over]; infer_instance
  have h (ρ : P.Y ⟶ Sp K) (w : p ≫ π = ρ) (l : LocalLifts M (period ∘ p.an w)) :
      LocalLifts M (period ∘ p.an (π' := π) rfl) := by subst ρ; exact l
  have lift := LocalLifts.transfer_across_common c (h _ hp.over hl) (cells _ _ _ c)
  have hq₁ (ρ : Q.Y ⟶ Sp K) (w : q ≫ π = ρ) : LocalLifts M (period ∘ q.an w) := by
    subst ρ; exact lift
  exact hq₁ _ hq.over

/-- Both routes supply the actual modification on every positive integral
closed subnode. No such modification or rank hypothesis appears in `Route`. -/
theorem Route.nodes [IsQuasiProjective π] [NoetherianSpace A]
    (route : Route M period) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X] (hd : 0 < topologicalKrullDim X) :
    Nonempty (Node M period j) := by
  cases route with
  | klt i hi hp hl cmp =>
    obtain ⟨n, _⟩ := klt_node (klt_descent hp hi cmp hf hl) hf j
    exact ⟨n⟩
  | isolated hp hl dim =>
    obtain ⟨n, _⟩ := Positive.TheoremSix.isolated hp dim hf hl j hd
    exact ⟨n⟩

end Positive.TheoremSix

namespace Positive.TheoremSix
open Bridge434.Cech PathGeneration Active Active.AbsoluteAtlas
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} [IsAffine D.U] [LocallyOfFiniteType (terminal.from D.U)]

/-- The closed immersion appearing in the effective recursion factors through
exactly the reduced absolute atlas, preserving both projections. -/
theorem factor_node (W : SchFT ℂ) (a : W.X ⟶ D.U) [AlgebraicGeometry.IsReduced W.X]
    (hc : IsClosedImmersion (prod.lift W.π a)) :
    ∃ g : W.X ⟶ (J₀ D).reduced.obj.X, IsClosedImmersion g ∧
      g ≫ (J₀ D).reduced.obj.π = W.π ∧ g ≫ (J₀ D).reductionObj.hom ≫ uMap D = a := by
  let f := prod.lift W.π a ≫ (objIso D).inv
  have hf : IsClosedImmersion f := by unfold f; infer_instance
  obtain ⟨g, hg⟩ := AtlasReduction.exists_lift f
  have : IsClosedImmersion (g ≫ AtlasReduction.ι (R₀ D).U) := hg.symm ▸ hf
  refine ⟨g, IsClosedImmersion.of_comp g (AtlasReduction.ι (R₀ D).U), ?_, ?_⟩
  · change g ≫ AtlasReduction.ι (R₀ D).U ≫ base D = W.π
    rw [← Category.assoc, hg, ← objIso_fst]
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_fst]
  · change g ≫ AtlasReduction.ι (R₀ D).U ≫ uMap D = a
    rw [← Category.assoc, hg, ← objIso_snd]
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_snd]


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}

/-- Integral changes of marking act on the full positive flag space. -/
scoped instance markingAction (M : Model V) : MulAction (Marking M) (Flag M) where
  smul := move
  one_smul B := by
    apply VHS.Flag.ext
    funext i
    change (B.fil i).map (LinearMap.id (R := ℂ)) = _
    exact Submodule.map_id _
  mul_smul g h B := by
    apply VHS.Flag.ext
    funext i
    exact Submodule.map_comp h.val.toLinearMap g.val.toLinearMap (B.fil i)

scoped instance markingCountable (M : Model V) : Countable (Marking M) := countable_marking M

theorem marking_hol (g : Marking M) (z : Flag M) : HolAt (fun y : Flag M ↦ g • y) z := by
  apply holAt_flag_of_isometry g.val g.property.1
  intro F i v
  change g.val v ∈ (F.fil i).map g.val.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℂ V] in
theorem same_orbit {B C : Flag M} (h : M.orbit B.fil = M.orbit C.fil) :
    MulAction.orbit (Marking M) B = MulAction.orbit (Marking M) C := by
  have he : B.fil ∈ M.orbit C.fil := by
    rw [← h]
    exact ⟨LinearEquiv.refl ℂ V, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨g, hg, hΛ, hF⟩ := he
  refine MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g, hg, hΛ⟩, ?_⟩)
  symm
  apply VHS.Flag.ext
  ext n v
  obtain ⟨w, rfl⟩ := g.surjective v
  change g w ∈ B.fil n ↔ g w ∈ (C.fil n).map g.toLinearMap
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact hF n w

section Presentation
variable {A : Scheme.{0}} {π : A ⟶ Sp ℂ} [LocallyOfFinitePresentation π]
    {s : (Sp ℂ).pt ℂ} {period : π.An s → Set (Fil V)}

/-- Only the real-smooth test at singular centres, on descended representatives.
The complex plot test and both tests on the smooth locus follow from descent. -/
def SingularTests (M : Model V) (period : π.An s → Set (Fil V)) : Prop :=
  ∀ (U : Set (π.An s)) (B : π.An s → Flag M), IsOpen U → Descended period U B →
    ∀ y ∈ U, ¬π.SmoothAt y.val.support → ∀ {n : ℕ} (φ : Cn n → π.An s) (t : Cn n),
      φ t = y → RegAt .smooth φ t → RegAt .smooth (B ∘ φ) t

theorem hol_descended (ht : SingularTests M period) {U : Set (π.An s)}
    {B : π.An s → Flag M} (ho : IsOpen U) (hb : Descended period U B)
    {x : π.An s} (hx : x ∈ U) : HolAt B x := by
  have test {n : ℕ} (φ : Cn n → π.An s) (t : Cn n) (hφ : HolAt φ t) (ht : φ t ∈ U) :
      HolAt (B ∘ φ) t :=
    flag_horizontal_hol (F := B ∘ φ) ((hb.lifts φ t hφ ht).mono fun _ hz ↦ hz.2.1)
  filter_upwards [ho.eventually_mem hx] with y hy
  refine ⟨hb.continuousOn.continuousAt (ho.mem_nhds hy), ?_⟩
  intro l _ n p t e hp
  cases l with
  | hol => exact (test p t (regAt_cn.mpr hp) (e.symm ▸ hy)).plotAt
  | smooth =>
    by_cases hs : π.SmoothAt y.val.support
    · obtain ⟨c, hc⟩ := hs.hasDim_an (x := y)
      have h := test c.symm (c y) (c.symm_regAt (c.map_source hc)) (by rwa [c.left_inv hc])
      have hB : HolAt B y := (h.comp (c.regAt hc)).congr (by
        filter_upwards [c.eventually_left_inv hc] with z hz
        simp only [Function.comp_apply, hz])
      exact (hB.self_of_nhds.2 (Reg.smooth_le _) e hp)
    exact (ht U B ho hb y hy hs p t e (regAt_cn.mpr hp)).plotAt
end Presentation

variable {R : Atlas (Sp ℂ)} (J : ComplexAtlas R)

/-- The representatives on the actual atlas have the prescribed period at
all points, not just equality up to a newly chosen quotient. -/
theorem presentation [LocallyOfFinitePresentation J.obj.π]
    {period : J.obj.ratPt → Set (Fil V)} (h : AtlasLifts M period)
    (ht : SingularTests M period) (hinv : ∀ r, period (J.source r) = period (J.target r)) :
    ∃ P : J.GermPresentation.{0} (Marking M) M,
      ∀ i x, M.orbit (P.val i x).fil = period x.val := by
  choose U ho hm B hb using h
  refine ⟨{ Index := J.obj.ratPt, dom := U, val := fun i y ↦ B i y.val, isOpen := ho,
            cover := fun x ↦ ⟨x, hm x⟩, hol := ?_, isolated := ?_, horizontal := ?_, orbits := ?_ },
    fun i x ↦ (hb i).projects x.val x.property⟩
  · exact fun i y ↦ (hol_descended ht (ho i) (hb i) y.property).comp regAt_subtype_val
  · intro i
    intro x
    obtain ⟨O, hopen, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      ((hb i).fibres (B i x.val)).2 x.val ⟨x.property, rfl⟩
    have hx : x.val ∈ O := (show x.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) by rw [he]; exact rfl).1
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hopen.eventually_mem hx)] with y hy eq
    apply Subtype.ext
    exact show y.val ∈ ({x.val} : Set J.obj.ratPt) from he ▸
      (show y.val ∈ O ∩ (U i ∩ B i ⁻¹' {B i x.val}) from ⟨hy, y.property, eq⟩)
  · intro i Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    have hl := (hb i).lifts _ _ hφ hu
    refine ⟨_, c, B i ∘ j ∘ c.symm, hc, ?_, ?_⟩
    · filter_upwards [hφ.continuousAt.eventually ((ho i).eventually_mem hu)] with w hw
      exact ⟨hw,rfl⟩
    · exact (horizontal_iff_griffiths
        ((hol_descended ht (ho i) (hb i) hu).comp hφ)).mp (hl.self_of_nhds.2.1)
  · intro i j r hi hj
    apply same_orbit
    change M.orbit (B i _).fil = M.orbit (B j _).fil
    rw [(hb i).projects _ hi, (hb j).projects _ hj]
    exact hinv r

omit [IsAffine D.U] [LocallyOfFiniteType (terminal.from D.U)] in
/-- A node over a fixed embedding belongs to the reduction of that fibre. -/
theorem factor_fibre {σ : Sp ℂ ⟶ S} [IsSFT (pullback.fst σ D.p)]
    (W : SchFT ℂ) (a : W.X ⟶ D.U) [AlgebraicGeometry.IsReduced W.X]
    (w : W.π ≫ σ = a ≫ D.p) (hc : IsClosedImmersion (prod.lift W.π a)) :
    ∃ g : W.X ⟶ (RelativeDiagonal.J₀ D σ).reduced.obj.X, IsClosedImmersion g ∧
      g ≫ (RelativeDiagonal.J₀ D σ).reduced.obj.π = W.π ∧
      g ≫ (RelativeDiagonal.J₀ D σ).reductionObj.hom ≫ RelativeDiagonal.uMap D σ = a := by
  let f := pullback.lift W.π a w
  have hf : IsClosedImmersion f := RelativeDiagonal.closed_lift w.symm hc
  obtain ⟨g, hg⟩ := AtlasReduction.exists_lift f
  have : IsClosedImmersion (g ≫ AtlasReduction.ι (RelativeDiagonal.R₀ D σ).U) := hg.symm ▸ hf
  refine ⟨g, IsClosedImmersion.of_comp g (AtlasReduction.ι (RelativeDiagonal.R₀ D σ).U), ?_, ?_⟩
  · change g ≫ AtlasReduction.ι (RelativeDiagonal.R₀ D σ).U ≫ pullback.fst σ D.p = W.π
    rw [← Category.assoc, hg]; exact pullback.lift_fst _ _ _
  · change g ≫ AtlasReduction.ι (RelativeDiagonal.R₀ D σ).U ≫ pullback.snd σ D.p = a
    rw [← Category.assoc, hg]; exact pullback.lift_snd _ _ _

#print axioms klt_descent
#print axioms isolated
#print axioms Route.nodes
#print axioms Node.ranked
#print axioms across
#print axioms presentation
#print axioms factor_fibre
end Positive.TheoremSix
end
