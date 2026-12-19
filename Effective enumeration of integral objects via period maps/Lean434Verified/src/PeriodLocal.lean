import PeriodComparison
import Q478.LegendreRigidity
import Mathlib.Topology.Homotopy.Lifting

/-!
# The covering of germs of polarized period lifts

On an open part of a complex Banach space a coarse orbit map admitting local
holomorphic lifts has a canonical covering of germs of such lifts. The sheets
are translates modulo the stabilizer of the *germ*. Point stabilizers need not
be locally constant. Countability, Baire and analytic continuation suffice;
there is no input cocycle or choice of compatible markings.
-/

noncomputable section
open Filter Set Topology
namespace Q478.Twelve.PeriodLocal

/-- Coordinates on a period domain, the orbit test, and holomorphicity of changes
of marking. The coarse map need not have a lift everywhere. -/
structure Model (E G Y V B : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Group G] [MulAction G Y] [NormedAddCommGroup V] [NormedSpace ℂ V] where
  coord : Y → V
  inj : Function.Injective coord
  q : Y → B
  coarse : E → B
  orbit : ∀ y z, q y = q z ↔ ∃ g : G, g • z = y
  analytic : ∀ (g : G) (F : E → Y) (x : E), AnalyticAt ℂ (coord ∘ F) x →
    AnalyticAt ℂ (fun y ↦ coord (g • F y)) x

namespace Model
variable {E G Y V B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [MulAction G Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (M : Model E G Y V B) {F H : E → Y} {x : E} {U : Set E}

/-- A lift as a germ on the ambient open set. -/
def Sol (F : E → Y) (x : E) : Prop :=
  AnalyticAt ℂ (M.coord ∘ F) x ∧ ∀ᶠ y in 𝓝 x, M.q (F y) = M.coarse y

variable {M} in
theorem Sol.translate (h : M.Sol F x) (g : G) : M.Sol (fun y ↦ g • F y) x := by
  refine ⟨M.analytic g F x h.1, h.2.mono fun y hy ↦ ?_⟩
  exact ((M.orbit _ _).mpr ⟨g, rfl⟩).trans hy

variable {M} in
theorem Sol.near [CompleteSpace V] (h : M.Sol F x) : ∀ᶠ y in 𝓝 x, M.Sol F y :=
  h.1.eventually_analyticAt.and h.2.eventually_nhds

/-- The total space remembers the base point and the actual analytic germ. -/
structure Point where
  base : E
  germ : Germ (𝓝 base) Y
  valid : ∃ F : E → Y, M.Sol F base ∧ germ = ↑F

def branch (F : E → Y) (x : E) (h : M.Sol F x) : M.Point := ⟨x, ↑F, F, h, rfl⟩

def proj (p : M.Point) := p.base

def develop (p : M.Point) : Y := p.germ.value

theorem cases_branch (p : M.Point) : ∃ F x, ∃ h : M.Sol F x, p = M.branch F x h := by
  rcases p with ⟨x, w, F, h, rfl⟩
  exact ⟨F, x, h, rfl⟩

theorem branch_eq (h : M.Sol F x) (k : M.Sol H x) :
    M.branch F x h = M.branch H x k ↔ F =ᶠ[𝓝 x] H := by
  simp only [branch, Point.mk.injEq, heq_eq_eq, true_and, Germ.coe_eq]

theorem develop_projects (p : M.Point) : M.q (M.develop p) = M.coarse (M.proj p) := by
  obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
  exact h.2.self_of_nhds

/-- Final topology for the local sections given by analytic representatives. -/
instance pointTopology : TopologicalSpace M.Point where
  IsOpen W := ∀ (F : E → Y) (x : E) (h : M.Sol F x), M.branch F x h ∈ W →
    ∀ᶠ y in 𝓝 x, ∀ k : M.Sol F y, M.branch F y k ∈ W
  isOpen_univ _ _ _ _ := Eventually.of_forall fun _ _ ↦ mem_univ _
  isOpen_inter _ _ ha hb F x h hx := by
    filter_upwards [ha F x h hx.1, hb F x h hx.2] with y hy hz k
    exact ⟨hy k, hz k⟩
  isOpen_sUnion _ ha F x h hx := by
    obtain ⟨W, hw, he⟩ := mem_sUnion.mp hx
    exact (ha W hw F x h he).mono fun y hy k ↦ mem_sUnion.mpr ⟨W, hw, hy k⟩

theorem continuous_proj : Continuous M.proj := by
  refine continuous_def.mpr fun U ho F x h hx ↦ ?_
  exact (ho.eventually_mem (show x ∈ U from hx)).mono fun y hy _ ↦ hy

/-- An entire sheet over `U` described by one lift. -/
def sheet (U : Set E) (F : E → Y) : Set M.Point :=
  {p | M.proj p ∈ U ∧ p.germ = ↑F}

theorem sheet_open (ho : IsOpen U) (F : E → Y) : IsOpen (M.sheet U F) := by
  intro H x h hx
  have he : H =ᶠ[𝓝 x] F := Germ.coe_eq.mp hx.2
  filter_upwards [ho.eventually_mem (show x ∈ U from hx.1), he.eventually_nhds] with y hy he' _
  exact ⟨hy, Germ.coe_eq.mpr he'⟩

theorem sheet_inj (U : Set E) (F : E → Y) : InjOn M.proj (M.sheet U F) := by
  rintro ⟨x, u, hu⟩ h ⟨y, v, hv⟩ k e
  change x = y at e
  subst y
  have he : u = v := h.2.trans k.2.symm
  subst v
  rfl

theorem sheet_surj (hF : ∀ y ∈ U, M.Sol F y) : SurjOn M.proj (M.sheet U F) U :=
  fun x hx ↦ ⟨M.branch F x (hF x hx), ⟨hx, rfl⟩, rfl⟩

theorem sheet_open_iff (ho : IsOpen U) (hF : ∀ y ∈ U, M.Sol F y) {W : Set E} (hw : W ⊆ U) :
    IsOpen W ↔ IsOpen (M.proj ⁻¹' W ∩ M.sheet U F) := by
  refine ⟨fun h ↦ (h.preimage M.continuous_proj).inter (M.sheet_open ho F), ?_⟩
  intro h
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h' := h F x (hF x (hw hx)) ⟨hx, hw hx, rfl⟩
  filter_upwards [ho.eventually_mem (hw hx), h'] with y hy hk
  exact (hk (hF y hy)).1

/-- Two branches that meet as germs anywhere on a connected open set coincide there. -/
theorem sheet_eq (ho : IsOpen U) (hc : IsConnected U) (hF : ∀ y ∈ U, M.Sol F y)
    (hH : ∀ y ∈ U, M.Sol H y) {p : M.Point} (hp : p ∈ M.sheet U F) (hq : p ∈ M.sheet U H) :
    M.sheet U F = M.sheet U H := by
  have he : F =ᶠ[𝓝 p.base] H := Germ.coe_eq.mp (hp.2.symm.trans hq.2)
  have ha : AnalyticOnNhd ℂ (M.coord ∘ F) U := fun y hy ↦ (hF y hy).1
  have hb : AnalyticOnNhd ℂ (M.coord ∘ H) U := fun y hy ↦ (hH y hy).1
  have hg := ha.eqOn_of_preconnected_of_eventuallyEq hb hc.isPreconnected hp.1
    (he.mono fun _ h ↦ congrArg M.coord h)
  ext q
  refine and_congr_right fun hy ↦ ?_
  have hh : (↑F : Germ (𝓝 q.base) Y) = ↑H := Germ.coe_eq.mpr
    ((ho.eventually_mem hy).mono fun _ h ↦ M.inj (hg h))
  rw [hh]

/-- Pointwise agreement in the orbit space implies a constant change of marking
on a neighbourhood. This uses no freeness or discreteness of the period action. -/
theorem change_germ [Countable G] [CompleteSpace E] [CompleteSpace V]
    (h : M.Sol F x) (k : M.Sol H x) : ∃ g : G, (fun y ↦ g • F y) =ᶠ[𝓝 x] H := by
  obtain ⟨D, ⟨ho, hx, hc⟩, hD⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (show {y | _} ∈ 𝓝 x from h.near.and k.near)
  let _ : BaireSpace D := ho.baireSpace
  have ha (g : G) : AnalyticOnNhd ℂ (fun y ↦ M.coord (g • F y)) D :=
    fun _ hy ↦ ((hD hy).1.translate g).1
  have hb : AnalyticOnNhd ℂ (M.coord ∘ H) D := fun _ hy ↦ (hD hy).2.1
  obtain ⟨g, hg⟩ := Q478.Hodge.exists_analytic_change ho hc ha hb (fun y hy ↦ by
    obtain ⟨g, hg⟩ := (M.orbit _ _).mp ((hD hy).2.2.self_of_nhds.trans
      (hD hy).1.2.self_of_nhds.symm)
    exact ⟨g, congrArg M.coord hg⟩)
  exact ⟨g, (ho.eventually_mem hx).mono fun y hy ↦ M.inj (hg hy)⟩

/-! ## Trivializations, with redundant translates identified -/

/-- On a small connected open neighbourhood, all translates are entire sheets.
Index by the distinct sheets themselves, so no freeness hypothesis enters. -/
theorem evenly [Countable G] [CompleteSpace E] [CompleteSpace V] (h : M.Sol F x) :
    IsEvenlyCovered M.proj x (M.proj ⁻¹' {x}) := by
  obtain ⟨D, ⟨ho, hx, hc⟩, hD⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (show {y | M.Sol F y} ∈ 𝓝 x from h.near)
  let T (g : G) := M.sheet D (fun y ↦ g • F y)
  let I := ↥(range T)
  let W : I → Set M.Point := Subtype.val
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : Nonempty I := ⟨⟨T 1, 1, rfl⟩⟩
  let : Nonempty (E → M.Point) := ⟨fun _ ↦ M.branch F x h⟩
  have ht (g : G) : ∀ y ∈ D, M.Sol (fun z ↦ g • F z) y := fun _ hy ↦ (hD hy).translate g
  have hi (i : I) : InjOn M.proj (W i) := by
    obtain ⟨s, g, rfl⟩ := i
    exact M.sheet_inj _ _
  have hs (i : I) : SurjOn M.proj (W i) D := by
    obtain ⟨s, g, rfl⟩ := i
    exact M.sheet_surj (ht g)
  have he (i : I) {A : Set E} (ha : A ⊆ D) : IsOpen A ↔ IsOpen (M.proj ⁻¹' A ∩ W i) := by
    obtain ⟨s, g, rfl⟩ := i
    exact M.sheet_open_iff ho (ht g) ha
  have hd : Pairwise (Function.onFun Disjoint W) := by
    rintro ⟨s, g, rfl⟩ ⟨t, b, rfl⟩ hne
    exact disjoint_left.mpr fun p hp hq ↦ hne (Subtype.ext (M.sheet_eq ho hc (ht g) (ht b) hp hq))
  have ha : M.proj ⁻¹' D ⊆ ⋃ i, W i := by
    intro p hp
    obtain ⟨H, y, k, rfl⟩ := M.cases_branch p
    obtain ⟨g, hg⟩ := M.change_germ (hD hp) k
    exact mem_iUnion.mpr ⟨⟨T g, g, rfl⟩, hp, Germ.coe_eq.mpr hg.symm⟩
  let e := IsOpen.trivializationDiscrete (f := M.proj) W D ho he hi hs hd ha
  exact (IsEvenlyCovered.of_trivialization (t := e) (show x ∈ e.baseSet from hx)).to_isEvenlyCovered_preimage

/-- Restriction to any locus of local liftability, with the actual subspace topology. -/
abbrev projection (S : Set E) := S.restrictPreimage M.proj

theorem covering [Countable G] [CompleteSpace E] [CompleteSpace V] {S : Set E}
    (hs : ∀ x ∈ S, ∃ F, M.Sol F x) :
    IsCoveringMap (M.projection S) ∧ Function.Surjective (M.projection S) := by
  have hc : IsCoveringMapOn M.proj S := fun x hx ↦ (hs x hx).elim fun _ h ↦ M.evenly h
  refine ⟨hc.isCoveringMap_restrictPreimage S, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨F, h⟩ := hs x hx
  exact ⟨⟨M.branch F x h, hx⟩, rfl⟩

/-- The tautological lift is continuous in the analytic coordinates. -/
theorem continuous_develop : Continuous (M.coord ∘ M.develop) := by
  refine continuous_def.mpr fun W ho F x h hx ↦ ?_
  have ha := h.1.continuousAt.eventually (ho.eventually_mem
    (show (M.coord ∘ F) x ∈ W from hx))
  exact ha.mono fun _ hy _ ↦ hy

theorem continuous_branch {S : Set E} (h : ∀ x ∈ S, M.Sol F x) :
    Continuous (fun x : S ↦ M.branch F x.val (h x.val x.property)) := by
  refine continuous_def.mpr fun W ho ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have ha := ho F x.val (h _ x.property) hx
  have ht : Tendsto (fun y : S ↦ y.val) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
  exact (ht.eventually ha).mono fun y hy ↦ hy (h _ y.property)

/-! ## Deck action and stabilizers -/

def changeBy (g : G) (p : M.Point) : M.Point where
  base := p.base
  germ := p.germ.map (g • ·)
  valid := by
    obtain ⟨F, h, he⟩ := p.valid
    exact ⟨_, h.translate g, by rw [he]; rfl⟩

instance pointAction : MulAction G M.Point where
  smul := M.changeBy
  one_smul p := by
    obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
    exact (M.branch_eq (h.translate 1) h).mpr (Eventually.of_forall fun _ ↦ one_smul _ _)
  mul_smul g b p := by
    obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
    exact (M.branch_eq (h.translate (g * b)) ((h.translate b).translate g)).mpr
      (Eventually.of_forall fun _ ↦ mul_smul _ _ _)

@[simp] theorem proj_smul (g : G) (p : M.Point) : M.proj (g • p) = M.proj p := rfl

theorem develop_smul (g : G) (p : M.Point) : M.develop (g • p) = g • M.develop p := by
  obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
  rfl

theorem smul_branch_eq (g : G) (h : M.Sol F x) (k : M.Sol H x) :
    g • M.branch F x h = M.branch H x k ↔ (fun y ↦ g • F y) =ᶠ[𝓝 x] H :=
  M.branch_eq (h.translate g) k

theorem germ_stabilizer (g : G) (h : M.Sol F x) :
    g ∈ MulAction.stabilizer G (M.branch F x h) ↔ ∀ᶠ y in 𝓝 x, g • F y = F y :=
  M.smul_branch_eq g h h

instance pointContinuous : ContinuousConstSMul G M.Point where
  continuous_const_smul g := by
    refine continuous_def.mpr fun W ho F x h hx ↦ ?_
    exact (ho _ _ (h.translate g) hx).mono fun y hy k ↦ hy (k.translate g)

theorem proj_eq_iff [Countable G] [CompleteSpace E] [CompleteSpace V] (p r : M.Point) :
    M.proj p = M.proj r ↔ p ∈ MulAction.orbit G r := by
  obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
  obtain ⟨H, y, k, rfl⟩ := M.cases_branch r
  constructor
  · intro e
    change x = y at e
    subst y
    obtain ⟨g, hg⟩ := M.change_germ k h
    exact ⟨g, (M.smul_branch_eq g k h).mpr hg⟩
  · rintro ⟨g, hg⟩
    exact (congrArg M.proj hg).symm

/-- Fibers of the covering of germs are coset spaces, even for nonnormal stabilizers. -/
def fiberCosets [Countable G] [CompleteSpace E] [CompleteSpace V] (p : M.Point) :
    (M.proj ⁻¹' {M.proj p}) ≃ (G ⧸ MulAction.stabilizer G p) :=
  (Set.equivOfEq (show M.proj ⁻¹' {M.proj p} = MulAction.orbit G p from
    Set.ext fun r ↦ M.proj_eq_iff r p)).trans (MulAction.orbitEquivQuotientStabilizer G p)

theorem countable_fiber [Countable G] [CompleteSpace E] [CompleteSpace V] (x : E) :
    (M.proj ⁻¹' {x}).Countable := by
  by_cases hx : x ∈ range M.proj
  · obtain ⟨p, rfl⟩ := hx
    exact (countable_range (fun g : G ↦ g • p)).mono fun r hr ↦ (M.proj_eq_iff r p).mp hr
  exact countable_empty.mono fun p hp ↦ (hx ⟨p, hp⟩).elim

abbrev Above (S : Set E) := ↥(M.proj ⁻¹' S)

instance aboveAction (S : Set E) : MulAction G (M.Above S) :=
  SubMulAction.mulAction ⟨M.proj ⁻¹' S, fun _ _ h ↦ h⟩

instance aboveContinuous (S : Set E) : ContinuousConstSMul G (M.Above S) where
  continuous_const_smul g := (continuous_const_smul g |>.comp continuous_subtype_val).subtype_mk _

theorem proj_restrict_iff [Countable G] [CompleteSpace E] [CompleteSpace V]
    {S : Set E} (p r : M.Above S) :
    M.projection S p = M.projection S r ↔ p ∈ MulAction.orbit G r := by
  refine (Subtype.ext_iff.trans (M.proj_eq_iff p.val r.val)).trans ?_
  exact exists_congr fun g ↦ ⟨fun he ↦ Subtype.ext he, fun he ↦ congrArg Subtype.val he⟩

/-- On every sheet the developing map is the given holomorphic lift in
projection coordinates. This is a statement about the actual topology upstairs. -/
theorem local_develop (p : M.Point) :
    ∃ F, M.Sol F (M.proj p) ∧ M.develop =ᶠ[𝓝 p] F ∘ M.proj := by
  obtain ⟨F, h, he⟩ := p.valid
  refine ⟨F, h, ?_⟩
  filter_upwards [(M.sheet_open isOpen_univ F).eventually_mem
    (show p ∈ M.sheet univ F from ⟨mem_univ _, he⟩)] with r hr
  exact congrArg Germ.value hr.2

def developing (S : Set E) (p : M.Above S) := M.develop p.val

theorem developing_smul {S : Set E} (g : G) (p : M.Above S) :
    M.developing S (g • p) = g • M.developing S p := M.develop_smul g p.val

/-- Discrete fibers of the coarse map imply discrete fibers upstairs,
even if the point stabilizers in the period domain are infinite. -/
theorem developing_discrete {S : Set E} (z : Y)
    (hd : IsDiscrete {x ∈ S | M.coarse x = M.q z}) :
    IsDiscrete (M.developing S ⁻¹' {z}) := by
  have h := hd.preimage' (M.continuous_proj.comp
    (continuous_subtype_val : Continuous (Subtype.val : M.Above S → M.Point))).continuousOn
  apply IsDiscrete.mono (h ?_)
  · intro p hp
    exact ⟨p.property, (M.develop_projects p.val).symm.trans (congrArg M.q hp)⟩
  · intro x
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    obtain ⟨F, _, he⟩ := p.val.valid
    refine ⟨Subtype.val ⁻¹' M.sheet univ F, (M.sheet_open isOpen_univ F).preimage
      continuous_subtype_val, eq_singleton_iff_unique_mem.mpr ⟨⟨⟨mem_univ _, he⟩, hp⟩, ?_⟩⟩
    exact fun r hr ↦ Subtype.ext (M.sheet_inj _ _ hr.1 ⟨mem_univ _, he⟩
      (Eq.trans hr.2 (Eq.symm hp)))

/-- Over a fixed parameter any two germs with the same value are related by
the stabilizer of that value. Finiteness of that stabilizer therefore suffices. -/
theorem developing_finite [Countable G] [CompleteSpace E] [CompleteSpace V]
    {S : Set E} (z : Y) (hf : {x ∈ S | M.coarse x = M.q z}.Finite)
    (hz : {g : G | g • z = z}.Finite) : (M.developing S ⁻¹' {z}).Finite := by
  apply Set.Finite.of_finite_fibers (fun p : M.Above S ↦ M.proj p.val)
  · refine hf.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.property, (M.develop_projects p.val).symm.trans (congrArg M.q hp)⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine (hz.image fun g ↦ g • p).subset ?_
    rintro r ⟨hr, he⟩
    obtain ⟨g, rfl⟩ := (M.proj_restrict_iff r p).mp (Subtype.ext he)
    refine ⟨g, ?_, rfl⟩
    change M.developing S p = z at hp
    change M.developing S (g • p) = z at hr
    rwa [M.developing_smul, hp] at hr

/-- The local system of sets with transport along homotopy classes of paths. -/
def localSystem [Countable G] [CompleteSpace E] [CompleteSpace V] {S : Set E}
    (hs : ∀ x ∈ S, ∃ F, M.Sol F x) : CategoryTheory.Functor (FundamentalGroupoid S) Type :=
  (M.covering hs).1.monodromyFunctor

/-- The additional condition for a principal covering is precisely freeness on
lift germs above the chosen set, with no requirement on stabilizers of values. -/
theorem principal [Countable G] [CompleteSpace E] [CompleteSpace V] {S : Set E}
    (hs : ∀ x ∈ S, ∃ F, M.Sol F x)
    (hf : ∀ x ∈ S, ∀ F, M.Sol F x → ∀ g : G, (∀ᶠ y in 𝓝 x, g • F y = F y) → g = 1) :
    IsQuotientCoveringMap (M.projection S) G := by
  obtain ⟨hc, hsur⟩ := M.covering hs
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
    ⟨hc, hsur, M.aboveContinuous S, ?_, M.proj_restrict_iff _ _⟩
  refine { right_cancel' := ?_ }
  rintro g b ⟨p, hp⟩ he
  obtain ⟨F, x, h, rfl⟩ := M.cases_branch p
  have he' : g • M.branch F x h = b • M.branch F x h := congrArg Subtype.val he
  apply inv_mul_eq_one.mp
  apply hf x hp F h
  exact (M.smul_branch_eq _ h h).mp (by rw [mul_smul, ← he', inv_smul_smul])

/-! ## Gluing criterion -/

/-- A continuous section of the covering develops to an actual global holomorphic
lift on the open set. No gluing data on a previously chosen cover are needed. -/
theorem section_iff [Nonempty Y] {S : Set E} (ho : IsOpen S) :
    (∃ s : S → M.Above S, Continuous s ∧ Function.RightInverse s (M.projection S)) ↔
      ∃ F : E → Y, ∀ x ∈ S, M.Sol F x := by
  classical
  constructor
  · rintro ⟨s, hs, hr⟩
    let L := fun x : E ↦ if hx : x ∈ S then M.develop (s ⟨x, hx⟩).val else Classical.arbitrary Y
    refine ⟨L, fun x hx ↦ ?_⟩
    have hp : M.proj (s ⟨x, hx⟩).val = x := congrArg Subtype.val (hr ⟨x, hx⟩)
    obtain ⟨F, h, he⟩ := (s ⟨x, hx⟩).val.valid
    have hf : M.Sol F x := hp ▸ (show M.Sol F (M.proj (s ⟨x, hx⟩).val) from h)
    have hn := ((M.sheet_open isOpen_univ F).preimage
      (continuous_subtype_val.comp hs)).mem_nhds (x := (⟨x, hx⟩ : S)) ⟨mem_univ _, he⟩
    have hl : F =ᶠ[𝓝 x] L := by
      filter_upwards [ho.isOpenMap_subtype_val.image_mem_nhds hn] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      dsimp only [L]
      rw [dite_eq_left z.property]
      have hv : M.develop (s z).val = F (M.proj (s z).val) := congrArg Germ.value hz.2
      exact (hv.trans (congrArg F (congrArg Subtype.val (hr z)))).symm
    refine ⟨hf.1.congr (hl.mono fun _ h ↦ congrArg M.coord h), ?_⟩
    filter_upwards [hl, hf.2] with y hy hq
    exact (congrArg M.q hy).symm.trans hq
  · rintro ⟨F, hf⟩
    exact ⟨fun x ↦ ⟨M.branch F x.val (hf _ x.property), x.property⟩,
      (M.continuous_branch hf).subtype_mk _, fun _ ↦ rfl⟩

/-- Simply connected open sets have a single global lift. This also works in the
presence of nontrivial stabilizers of germs. -/
theorem simply_connected_lift [Countable G] [CompleteSpace E] [CompleteSpace V]
    {S : Set E} [SimplyConnectedSpace S] (ho : IsOpen S)
    (hs : ∀ y ∈ S, ∃ H, M.Sol H y) : ∃ H, ∀ y ∈ S, M.Sol H y := by
  let _ : LocallyPathConnectedSpace S := ho.locallyPathConnectedSpace
  obtain ⟨hc, hsur⟩ := M.covering hs
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨p, hp⟩ := hsur x
  let _ : Nonempty Y := ⟨M.develop p.val⟩
  obtain ⟨s, ⟨_, he⟩, _⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id S) x p hp
  exact (M.section_iff ho).mp ⟨s, s.continuous, fun y ↦ congrFun he y⟩

/-- Any one specified initial germ continues on the whole simply connected
open set. Equality is asserted only there, with no claim outside `S`. -/
theorem continue_germ [Countable G] [CompleteSpace E] [CompleteSpace V]
    {S : Set E} [SimplyConnectedSpace S] (ho : IsOpen S)
    (hs : ∀ y ∈ S, ∃ H, M.Sol H y) (hx : x ∈ S) (hf : M.Sol F x) :
    ∃ H, (∀ y ∈ S, M.Sol H y) ∧ H =ᶠ[𝓝 x] F ∧
      ∀ K, (∀ y ∈ S, M.Sol K y) → K =ᶠ[𝓝 x] F → EqOn H K S := by
  obtain ⟨H, hh⟩ := M.simply_connected_lift ho hs
  obtain ⟨g, hg⟩ := M.change_germ (hh x hx) hf
  refine ⟨fun y ↦ g • H y, fun y hy ↦ (hh y hy).translate g, hg, ?_⟩
  intro K hk he
  have ha : AnalyticOnNhd ℂ (fun y ↦ M.coord (g • H y)) S := fun _ hy ↦ ((hh _ hy).translate g).1
  have hb : AnalyticOnNhd ℂ (M.coord ∘ K) S := fun _ hy ↦ (hk _ hy).1
  have hpc : IsPreconnected S := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have h := ha.eqOn_of_preconnected_of_eventuallyEq hb hpc hx
    ((hg.trans he.symm).mono fun _ h ↦ congrArg M.coord h)
  exact fun _ hy ↦ M.inj (h hy)

end Model

/-! ## The whole weight-one period domain -/

open LegendreProduct LegendreProduct.PolarizedOrbit

section Flags
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {F : E → PeriodDomain n} {S : Set E}

theorem matrix_analytic_iff : AnalyticAt ℂ (PolarizedOrbit.matrix ∘ F) x ↔ MatrixAnalyticAt F x := by
  constructor
  · intro ha i j
    have hi := ((ContinuousLinearMap.proj i : Coordinates n →L[ℂ] (Fin n → ℂ)).analyticAt _).comp ha
    exact ((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp hi
  · intro h
    exact AnalyticAt.pi fun i ↦ AnalyticAt.pi (h i)

/-- The group is the full lattice-preserving symplectic group, and the coordinates
are the normalized Siegel matrices of arbitrary polarized flags. -/
def flags (f : E → PeriodTarget n) :
    Model E (integralSp n) (PeriodDomain n) (Coordinates n) (PeriodTarget n) where
  coord := PolarizedOrbit.matrix
  inj := matrix_injective n
  q := quotient
  coarse := f
  orbit _ _ := quotient_eq_iff
  analytic g _ _ h := matrix_analytic_iff.mpr
    (((matrix_analytic_iff.mp h).sections.translate g).matrix_analytic)

theorem flags_sol_iff (f : E → PeriodTarget n) :
    (flags f).Sol F x ↔ SectionsAt F x ∧ ∀ᶠ y in 𝓝 x, quotient (F y) = f y :=
  and_congr (matrix_analytic_iff.trans sections_iff_matrix.symm) Iff.rfl

theorem flags_solvable {f : E → PeriodTarget n} (ho : IsOpen S) (ha : FlagAtlas S f) :
    ∀ x ∈ S, ∃ F, (flags f).Sol F x := by
  intro x hx
  obtain ⟨F, hF, he⟩ := flagAtlas_iff.mp ha x hx
  exact ⟨F, (flags_sol_iff f).mpr ⟨hF, (he.and (ho.eventually_mem hx)).mono
    fun _ h ↦ (h.1 h.2).symm⟩⟩

theorem flags_covering [CompleteSpace E] {f : E → PeriodTarget n}
    (ho : IsOpen S) (ha : FlagAtlas S f) :
    IsCoveringMap ((flags f).projection S) ∧ Function.Surjective ((flags f).projection S) :=
  (flags f).covering (flags_solvable ho ha)

/-- On a simply connected open subset of a weight-one atlas, one chart
suffices, with its original Griffiths condition. -/
theorem flags_glue [CompleteSpace E] {f : E → PeriodTarget n} (ho : IsOpen S)
    (ha : FlagAtlas S f) {U : Set E} (hu : IsOpen U) (h : U ⊆ S) [SimplyConnectedSpace U] :
    ∃ C : FlagPatch S f, C.U = U ∧ ∀ y ∈ U, SectionsAt C.lift y ∧
      Q478.Hodge.HodgeGrading.HorizontalAt (fun z ↦ (C.lift z).val) y ∧ quotient (C.lift y) = f y := by
  obtain ⟨F, hf⟩ := (flags f).simply_connected_lift hu (fun y hy ↦ flags_solvable ho ha y (h hy))
  have hs (y) (hy : y ∈ U) := (flags_sol_iff f).mp (hf y hy)
  exact ⟨⟨U, hu, F, fun y hy ↦ (hs y hy).1.matrix_analytic,
    fun y hy _ ↦ (hs y hy).2.self_of_nhds.symm⟩, rfl,
    fun y hy ↦ ⟨(hs y hy).1, PolarizedOrbit.horizontal F y, (hs y hy).2.self_of_nhds⟩⟩

theorem product_covering (n : ℕ) :
    IsCoveringMap ((flags (compare n ∘ productPeriod)).projection (parameterDomain n)) ∧
    Function.Surjective ((flags (compare n ∘ productPeriod)).projection (parameterDomain n)) :=
  flags_covering (product_comparison n).1 (product_comparison n).2.2.1.toFlagAtlas

/-- On the covering, the full-domain developing map is locally a horizontal
holomorphic period map in projection coordinates. -/
theorem flags_develop {f : E → PeriodTarget n} (p : (flags f).Above S) :
    ∃ F : E → PeriodDomain n, SectionsAt F p.val.base ∧
      Q478.Hodge.HodgeGrading.HorizontalAt (fun z ↦ (F z).val) p.val.base ∧
      (∀ᶠ y in 𝓝 p.val.base, quotient (F y) = f y) ∧
      ∀ᶠ q in 𝓝 p, (flags f).developing S q = F q.val.base := by
  obtain ⟨F, hf, he⟩ := (flags f).local_develop p.val
  obtain ⟨hs, hq⟩ := (flags_sol_iff f).mp hf
  exact ⟨F, hs, PolarizedOrbit.horizontal _ _, hq, continuous_subtype_val.continuousAt.eventually he⟩

theorem product_develop_discrete (n : ℕ) (z : PeriodDomain n) :
    IsDiscrete ((flags (compare n ∘ productPeriod)).developing (parameterDomain n) ⁻¹' {z}) :=
  (flags _).developing_discrete z ((product_comparison n).2.2.1.finite (quotient z)).isDiscrete

end Flags

/-! ## Example 5.2, including the elliptic values of the modular invariant -/

namespace Legendre
open LegendrePeriod UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups

/-- The center acts trivially on the upper half-plane. -/
def projectivePerm : PSL(2, ℤ) →* Equiv.Perm ℍ :=
  QuotientGroup.lift (Subgroup.center SL(2, ℤ)) (MulAction.toPermHom SL(2, ℤ) ℍ) (by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext z : 1
    change g • z = z
    rcases (center_iff_sign g).mp hg with rfl | rfl
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul])

scoped instance projectiveAction : MulAction PSL(2, ℤ) ℍ :=
  MulAction.compHom ℍ projectivePerm

theorem project_smul (γ : SL(2, ℤ)) (z : ℍ) : projectMarking γ • z = γ • z := rfl

theorem project_surj : Function.Surjective projectMarking := QuotientGroup.mk_surjective

theorem countable : Countable PSL(2, ℤ) := by
  let M : SL(2, ℤ) → Fin 2 → Fin 2 → ℤ := fun g i j ↦ g i j
  have hm : Function.Injective M := fun _ _ e ↦
    Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun e i) j)
  let _ : Countable SL(2, ℤ) := hm.countable
  exact project_surj.countable

/-- The Legendre invariant in the global coordinate on the modular quotient. -/
def atlas : Model ℂ PSL(2, ℤ) ℍ ℂ ℂ where
  coord := fun z ↦ (z : ℂ)
  inj := fun _ _ h ↦ UpperHalfPlane.ext h
  q := modularJ
  coarse := Branch.legendreJ
  orbit y z := by
    rw [modularJ_eq_iff]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨γ, rfl⟩ := marking_surjective g
      exact ⟨projectMarking γ, hg⟩
    · rintro ⟨g, hg⟩
      obtain ⟨γ, rfl⟩ := project_surj g
      exact ⟨marking γ, hg⟩
  analytic g F x ha := by
    obtain ⟨γ, rfl⟩ := project_surj g
    have hp : 0 < (marking γ).val.val.det := by rw [WeightOne.det_eq]; exact one_pos
    have hh := (UpperHalfPlane.analyticAt_smul hp (F x)).comp_of_eq ha rfl
    simpa only [Function.comp_def, ofComplex_apply] using! hh

def base : Set ℂ := {t | (legendreCurve t).IsElliptic}

theorem base_open : IsOpen base := by
  rw [base, ← chart_cover]
  exact isOpen_iUnion fun C ↦ C.isOpen_domain

theorem chartSol (C : Chart) {x : ℂ} (hx : x ∈ C.domain) : atlas.Sol C.lift x :=
  ⟨C.analytic x hx, (C.isOpen_domain.eventually_mem hx).mono (C.equation · ·)⟩

theorem solvable (x : ℂ) (hx : x ∈ base) : ∃ F, atlas.Sol F x := by
  obtain ⟨h₀, h₁⟩ := (legendreCurve_isElliptic_iff x).mp hx
  obtain ⟨C, hc⟩ := exists_chart h₀ h₁
  exact ⟨C.lift, chartSol C hc⟩

/-- Every lift germ is represented by a chart as in Example 5.2. -/
theorem chart_of_sol {x : ℂ} (hx : x ∈ base) {F : ℂ → ℍ} (h : atlas.Sol F x) :
    ∃ C : Chart, x ∈ C.domain ∧ C.lift = F := by
  obtain ⟨U, hu, ho, hxU⟩ := mem_nhds_iff.mp (base_open.eventually_mem hx |>.and h.near)
  exact ⟨⟨U, ho, fun y hy ↦ (legendreCurve_isElliptic_iff y).mp (hu hy).1, F,
    fun _ hy ↦ (hu hy).2.1, fun _ hy ↦ (hu hy).2.2.self_of_nhds⟩, hxU, rfl⟩

/-- There is no need to delete the points over `j = 0` or `j = 1728`.
Only an element fixing the entire analytic germ can identify two sheets. -/
theorem free (x : ℂ) (hx : x ∈ base) (F : ℂ → ℍ) (h : atlas.Sol F x) (g : PSL(2, ℤ))
    (he : ∀ᶠ y in 𝓝 x, g • F y = F y) : g = 1 := by
  obtain ⟨C, hc, rfl⟩ := chart_of_sol hx h
  obtain ⟨γ, rfl⟩ := project_surj g
  exact (QuotientGroup.eq_one_iff γ).mpr ((C.germ_stabilizer_iff hc γ).mp he)

abbrev projection := atlas.projection base

/-- The principal covering of projective markings on the full elliptic locus. -/
theorem principal : IsQuotientCoveringMap projection PSL(2, ℤ) := by
  let _ : Countable PSL(2, ℤ) := countable
  exact atlas.principal solvable free

/-- In the coordinates of the covering projection, the developed period
is locally one of the original polarized horizontal Legendre charts. -/
theorem polarized_develop (p : atlas.Above base) :
    orbit (atlas.developing base p) = period p.val.base ∧
    WeightOne.Polarized (WeightOne.line (atlas.developing base p)) ∧
    ∃ C : Chart, p.val.base ∈ C.domain ∧
      Q478.Hodge.HodgeGrading.HasSectionsAt (WeightOne.filtration C.lift) p.val.base ∧
      Q478.Hodge.HodgeGrading.HorizontalAt (WeightOne.filtration C.lift) p.val.base ∧
      ∀ᶠ q in 𝓝 p, atlas.developing base q = C.lift q.val.base := by
  obtain ⟨F, hf, he⟩ := atlas.local_develop p.val
  obtain ⟨C, hc, rfl⟩ := chart_of_sol p.property hf
  have h : atlas.developing base p = C.lift p.val.base := he.self_of_nhds
  refine ⟨?_, WeightOne.polarized _, C, hc, WeightOne.sections (C.analytic _ hc),
    WeightOne.horizontal _ _, continuous_subtype_val.continuousAt.eventually he⟩
  exact (congrArg orbit h).trans (C.projects hc)

/-- A value stabilizer can be nontrivial but is finite, by proper discontinuity
of the integral modular action. -/
theorem finite_stabilizer (z : ℍ) : {g : PSL(2, ℤ) | g • z = z}.Finite := by
  have hi : Function.Injective marking := fun _ _ e ↦
    (mapGL_injective (S := ℝ)) (congrArg Subtype.val e)
  have hs := (ProperlyDiscontinuousSMul.finite_stabilizer' 𝒮ℒ z).preimage hi.injOn
  refine (hs.image projectMarking).subset ?_
  intro g hg
  obtain ⟨γ, rfl⟩ := project_surj g
  exact ⟨γ, hg, rfl⟩

/-- The developed period map on the entire covering still has finite fibers. -/
theorem developing_fibers (z : ℍ) : (atlas.developing base ⁻¹' {z}).Finite ∧
    IsDiscrete (atlas.developing base ⁻¹' {z}) := by
  let _ : Countable PSL(2, ℤ) := countable
  have hf : {x ∈ base | atlas.coarse x = atlas.q z}.Finite := by
    refine (legendreFiber_finite (modularJ z)).subset ?_
    rintro x ⟨hx, he⟩
    obtain ⟨h₀, h₁⟩ := (legendreCurve_isElliptic_iff x).mp hx
    exact ⟨h₀, h₁, he⟩
  exact ⟨atlas.developing_finite z hf (finite_stabilizer z), atlas.developing_discrete z hf.isDiscrete⟩

/-- Continue the given chart germ to any simply connected open subdomain of
the elliptic locus containing the initial point, uniquely on that subdomain. -/
theorem continue_chart (C : Chart) {x : ℂ} (hc : x ∈ C.domain) {U : Set ℂ}
    (ho : IsOpen U) (hu : U ⊆ base) (hx : x ∈ U) [SimplyConnectedSpace U] :
    ∃ D : Chart, D.domain = U ∧ D.lift =ᶠ[𝓝 x] C.lift ∧
      ∀ B : Chart, U ⊆ B.domain → B.lift =ᶠ[𝓝 x] C.lift → EqOn D.lift B.lift U := by
  let _ : Countable PSL(2, ℤ) := countable
  obtain ⟨H, hh, he, huniq⟩ := atlas.continue_germ ho (fun y hy ↦ solvable y (hu hy)) hx
    (chartSol C hc)
  exact ⟨⟨U, ho, fun y hy ↦ (legendreCurve_isElliptic_iff y).mp (hu hy), H,
    fun y hy ↦ (hh y hy).1, fun y hy ↦ (hh y hy).2.self_of_nhds⟩, rfl, he,
    fun B hb ↦ huniq B.lift (fun _ hy ↦ chartSol B (hb hy))⟩

def sheetAt (C : Chart) (x : ℂ) (hx : x ∈ C.domain) : atlas.Point :=
  atlas.branch C.lift x (chartSol C hx)

theorem continuous_sheetAt (C : Chart) :
    Continuous (fun x : C.domain ↦ sheetAt C x.val x.property) :=
  atlas.continuous_branch (fun _ hx ↦ chartSol C hx)

/-- The canonical Čech functions are exactly the changes between these sections. -/
theorem cech_iff (C D : Chart) {x : ℂ} (hc : x ∈ C.domain) (hd : x ∈ D.domain)
    (g : PSL(2, ℤ)) : C.cech D ⟨x, hc, hd⟩ = g ↔ g • sheetAt C x hc = sheetAt D x hd := by
  obtain ⟨γ, rfl⟩ := project_surj g
  exact (C.cech_eq_iff D _ γ).trans
    (atlas.smul_branch_eq (projectMarking γ) (chartSol C hc) (chartSol D hd)).symm

/-- A chart supplies a base marking in the actual fiber. -/
def marked (C : Chart) (x : base) (hx : x.val ∈ C.domain) : projection ⁻¹' {x} :=
  ⟨⟨sheetAt C x.val hx, x.property⟩, rfl⟩

/-- Transport acts on the right of a torsor with its left change of marking. -/
def transport {x : base} (e : projection ⁻¹' {x}) :
    FundamentalGroup base x →* (PSL(2, ℤ))ᵐᵒᵖ :=
  principal.fundamentalGroupToMulOpposite e

theorem transport_smul {x : base} (e : projection ⁻¹' {x}) (γ : FundamentalGroup base x) :
    (transport e γ).unop • e.val = (principal.isCoveringMap.monodromy γ e).val :=
  principal.unop_fundamentalGroupToMulOpposite_smul

/-- Changing the initial marking conjugates all loop transports by the actual
Čech change on the overlap. -/
theorem transport_cech (C D : Chart) (x : base) (hc : x.val ∈ C.domain) (hd : x.val ∈ D.domain)
    (γ : FundamentalGroup base x) :
    (transport (marked D x hd) γ).unop = C.cech D ⟨x.val, hc, hd⟩ *
      (transport (marked C x hc) γ).unop * (C.cech D ⟨x.val, hc, hd⟩)⁻¹ := by
  let g := C.cech D ⟨x.val, hc, hd⟩
  have he : principal.toPermFiber x g (marked C x hc) = marked D x hd :=
    Subtype.ext (Subtype.ext ((cech_iff C D hc hd g).mp rfl))
  apply (principal.isCancelSMul.right_cancel' _ _ (marked D x hd).val)
  rw [transport_smul, ← he, principal.monodromy_toPermFiber,
    principal.toPermFiber_apply_apply_coe, principal.toPermFiber_apply_apply_coe,
    mul_smul, inv_smul_smul, mul_smul, transport_smul]

/-- Each transport has a polarization-preserving integral representative on
the original weight-one vector space. We make no coherent choice of signs. -/
theorem transport_flag {x : base} (e : projection ⁻¹' {x}) (γ : FundamentalGroup base x) :
    ∃ A : SL(2, ℤ), projectMarking A = (transport e γ).unop ∧
      (WeightOne.line (atlas.developing base e.val)).map (WeightOne.act (marking A)) =
        WeightOne.line (atlas.developing base (principal.isCoveringMap.monodromy γ e).val) ∧
      ∀ v w, WeightOne.form (WeightOne.act (marking A) v) (WeightOne.act (marking A) w) =
        WeightOne.form v w := by
  obtain ⟨A, ha⟩ := project_surj (transport e γ).unop
  refine ⟨A, ha, ?_, WeightOne.isometry _⟩
  rw [WeightOne.act_line, ← transport_smul, atlas.developing_smul, ← ha, project_smul, marking_smul]

end Legendre
end Q478.Twelve.PeriodLocal
