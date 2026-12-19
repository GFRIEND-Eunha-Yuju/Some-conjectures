import ChartStep
import PeriodDifferential
import PositiveFlagPlots
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

/-!
# From the local lifts of Definition 1.2 to window charts (§§4.1–4.2)

The domain of a representative may be disconnected.  On the normalized atlas
we take one connected neighbourhood of each centre.  The coarse orbit value is
constructed using `Window.overlap`.  Discreteness is retained for the
actual lifts, independently of the topology of any orbit space.
-/

noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration

/-- A representative on an arbitrary open neighbourhood of one point. -/
structure LiftGerm {X : Type} [TopologicalSpace X] [Plots X]
    (P : Type) [TopologicalSpace P] [Plots P] (x : X) where
  dom : Set X
  isOpen : IsOpen dom
  mem : x ∈ dom
  val : dom → P
  hol : ∀ y, HolAt val y
  discrete : ∀ p, IsDiscrete (val ⁻¹' {p})

namespace LiftGerm
variable {X P : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace P] [Plots P]
  {x : X} (L : LiftGerm P x)

/-- Values off the domain are irrelevant for `ChartData`. -/
def extend (y : X) : P := by
  classical
  exact if h : y ∈ L.dom then L.val ⟨y,h⟩ else L.val ⟨x,L.mem⟩

theorem extend_eq {y : X} (h : y ∈ L.dom) : L.extend y = L.val ⟨y,h⟩ := by
  simp [extend,h]

theorem hol_restrict {A : Set X} (ha : A ⊆ L.dom) (y : A) :
    HolAt (A.domRestrict L.extend) y := by
  let ι : A → L.dom := fun z ↦ ⟨z.val,ha z.property⟩
  have he : A.domRestrict L.extend = L.val ∘ ι := funext fun z ↦ L.extend_eq (ha z.property)
  rw [he]
  have hι : HolAt ι y := regAt_subtype.mpr regAt_subtype_val
  exact (L.hol _).comp hι

theorem discrete_restrict {A : Set X} (ha : A ⊆ L.dom) (p : P) :
    IsDiscrete (A ∩ L.extend ⁻¹' {p}) := by
  have hd := (L.discrete p).image IsInducing.subtypeVal
  apply hd.mono
  rintro z ⟨hz,hp⟩
  exact ⟨⟨z,ha hz⟩,(L.extend_eq (ha hz)).symm.trans hp,rfl⟩

end LiftGerm

/-- Isolated fibres in the ambient neighbourhood form used by the rank argument. -/
theorem isolated_of_discrete_lift {X P : Type} [TopologicalSpace X]
    {A : Set X} {q : X → P} (ho : IsOpen A) (hd : ∀ p, IsDiscrete (A ∩ q ⁻¹' {p}))
    {x : X} (hx : x ∈ A) : ∀ᶠ y in 𝓝 x, q y = q x → y = x := by
  obtain ⟨U,hu,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hd (q x)) x ⟨hx,rfl⟩
  have h : x ∈ U := (show x ∈ U ∩ (A ∩ q ⁻¹' {q x}) by rw [he]; exact rfl).1
  filter_upwards [hu.eventually_mem h,ho.eventually_mem hx] with y hy hy' e
  exact show y ∈ ({x} : Set X) from he ▸ (show y ∈ U ∩ (A ∩ q ⁻¹' {q x}) from ⟨hy,hy',e⟩)

namespace ComplexAtlas
open OAI.NumberTheory.Transcendence.Geo
variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
    {P G U V : Type} [TopologicalSpace P] [Plots P] [Group G] [MulAction G P]
    [TopologicalSpace U] [TopologicalSpace V]

/-- Agreement is tested at the ends of actual arrows, for all representatives
whose domains contain the ends. -/
def GermOrbits (G : Type) [Group G] [MulAction G P] (L : ∀ x : J.obj.ratPt, LiftGerm P x) : Prop :=
  ∀ i j r (hi : J.source r ∈ (L i).dom) (hj : J.target r ∈ (L j).dom),
    ∃ g : G, g • (L i).val ⟨J.source r,hi⟩ = (L j).val ⟨J.target r,hj⟩

/-- Each point indexes its own chart.  In particular `i₀` can be prescribed
before choosing the refinement, even when the atlas has several components. -/
theorem windowCharts_of_germs [IsAffine D.U] (W : Window J.source J.target U V)
    (i₀ : J.obj.ratPt) (L : ∀ x : J.obj.ratPt, LiftGerm P x) (orb : J.GermOrbits G L) :
    ∃ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → P)
      (φ : V → Quotient (MulAction.orbitRel G P)),
      (∀ i, IsOpen (A i)) ∧ (∀ i, IsConnected (A i)) ∧ (∀ x, ∃ i, x ∈ A i) ∧
      (∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y) ∧
      (∀ i u, W.obj u ∈ A i → Quotient.mk _ (q i (W.obj u)) = φ (W.base u)) ∧
      (∀ i p, IsDiscrete (A i ∩ q i ⁻¹' {p})) ∧
      (∀ i, ∀ x ∈ A i, ∀ᶠ y in 𝓝 x, q i y = q i x → y = x) ∧
      (∀ i j r, J.source r ∈ A i → J.target r ∈ A j →
        ∃ g : G, g • q i (J.source r) = q j (J.target r)) ∧
      i₀ ∈ A i₀ ∧ (∀ i, i ∈ A i) ∧ (∀ i, A i ⊆ (L i).dom) ∧
      q = fun i ↦ (L i).extend := by
  have : IsSFT J.obj.π := J.objFT
  have : IsQuasiProjective J.obj.π := IsQuasiProjective.of_affine J.obj.π
  have := ret_ratPt_locallyPathConnected J.obj
  have nb (i : J.obj.ratPt) := (LocallyConnectedSpace.open_connected_basis i).mem_iff.mp
    ((L i).isOpen.mem_nhds (L i).mem)
  choose A hA sub using nb
  have ho (i) := (hA i).1
  have mem (i) := (hA i).2.1
  let q := fun i ↦ (L i).extend
  have arrows (i j r) (hi : J.source r ∈ A i) (hj : J.target r ∈ A j) :
      ∃ g : G, g • q i (J.source r) = q j (J.target r) := by
    dsimp only [q]
    rw [(L i).extend_eq (sub i hi),(L j).extend_eq (sub j hj)]
    exact orb i j r _ _
  choose σ hσ using W.onto
  let φ : V → Quotient (MulAction.orbitRel G P) := fun v ↦
    Quotient.mk _ (q (W.obj (σ v)) (W.obj (σ v)))
  have hd (i) := (L i).discrete_restrict (sub i)
  refine ⟨A,q,φ,ho,fun i ↦ (hA i).2.2,fun x ↦ ⟨x,mem x⟩,
    fun i ↦ (L i).hol_restrict (sub i),?_,hd,
    fun i _ hx ↦ isolated_of_discrete_lift (ho i) (hd i) hx,arrows,mem i₀,mem,sub,rfl⟩
  intro i u hu
  obtain ⟨r,hs,ht⟩ := W.overlap (σ (W.base u)) u (hσ _)
  have h := arrows (W.obj (σ (W.base u))) i r
  rw [hs,ht] at h
  unfold φ
  rw [Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact h (mem _) hu

end ComplexAtlas
end Positive.PathGeneration

#print axioms Positive.PathGeneration.ComplexAtlas.windowCharts_of_germs

namespace Positive.PeriodDifferential
open Module Positive.HodgeAdapter Q478.Hodge.HodgeGrading
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
  {F : E → Flag M} {s : Set E}

/-- The immersion locus is open and dense on the *whole* coordinate domain.
Only the actual flag fibres must be discrete. No condition on observation
fibres, and no single target coordinate chart over the whole domain, is used. -/
theorem immersion_of_discrete_flags (ho : IsOpen s)
    (hh : ∀ x ∈ s, Horizontal (fun z ↦ (F z).fil) x)
    (hi : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, F y = F x → y = x) :
    IsOpen {x | x ∈ s ∧ invisible (fun z ↦ (F z).fil) x = ⊥} ∧
    s ⊆ closure {x | x ∈ s ∧ invisible (fun z ↦ (F z).fil) x = ⊥} := by
  let good := {x | x ∈ s ∧ invisible (fun z ↦ (F z).fil) x = ⊥}
  have local_rank (a : E) (ha : a ∈ s) : ∃ t : Set E, a ∈ t ∧ IsOpen (t ∩ good) ∧
      t ⊆ closure (t ∩ good) := by
    have hd := (Horizontal.continuousAt (F := F) (hh a ha)).eventually (F a).hood_mem_nhds
    obtain ⟨t,ht,ot,at'⟩ := mem_nhds_iff.mp ((ho.eventually_mem ha).and hd)
    let g := fun z ↦ (F a).chart (F z)
    have hg (x) (hx : x ∈ t) : AnalyticAt ℂ g x :=
      (hh x (ht hx).1).analyticAt_chart (ht hx).2
    have hgi (x) (hx : x ∈ t) : ∀ᶠ y in 𝓝 x, g y = g x → y = x := by
      filter_upwards [ot.eventually_mem hx,hi x (ht hx).1] with y hy hy' he
      exact hy' ((F a).chart_injOn (ht hy).2 (ht hx).2 he)
    have he : {x | x ∈ t ∧ diffRank g x = finrank ℂ E} = t ∩ good := by
      ext x
      change (x ∈ t ∧ _) ↔ (x ∈ t ∧ x ∈ s ∧ _)
      apply and_congr_right
      intro hx
      rw [and_iff_right (ht hx).1,← chart_ker (hh x (ht hx).1) (ht hx).2,
        LinearMap.ker_eq_bot,full_rank_iff]
      rfl
    have h := full_rank_open_dense ot (fun x hx ↦ (hg x hx).contDiffAt) hgi
    rw [he] at h
    exact ⟨t,at',h⟩
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨t,hat,ho',_⟩ := local_rank a ha.1
    exact mem_of_superset (ho'.mem_nhds ⟨hat,ha⟩) inter_subset_right
  · intro a ha
    obtain ⟨t,hat,_,hd⟩ := local_rank a ha
    exact closure_mono inter_subset_right (hd hat)

/-- The centralizer of any family of marking changes fixing this lift has the
same immersion locus, including for the full fixing family. -/
theorem central_immersion_of_discrete_flags {C : Type} [NormedAddCommGroup C]
    [NormedSpace ℂ C] [FiniteDimensional ℂ C] {H : Set (V →ₗ[ℂ] V)}
    (e : C ≃ₗ[ℂ] commutant H) (hs : H ⊆ fixing M (fun y ↦ (F y).fil) s)
    (ho : IsOpen s) (hh : ∀ x ∈ s, Horizontal (fun z ↦ (F z).fil) x)
    (hi : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, F y = F x → y = x) :
    let c := fun y ↦ centralFil e (F y).fil
    (∀ x ∈ s, Horizontal c x ∧ invisible c x = invisible (fun z ↦ (F z).fil) x) ∧
    IsOpen {x | x ∈ s ∧ invisible c x = ⊥} ∧ s ⊆ closure {x | x ∈ s ∧ invisible c x = ⊥} := by
  let c := fun y ↦ centralFil e (F y).fil
  have hc (x) (hx : x ∈ s) : Horizontal c x ∧
      invisible c x = invisible (fun z ↦ (F z).fil) x := by
    have h := transfer_at e hs (ho.mem_nhds hx) (Eventually.of_forall fun y ↦ (F y).pos) (hh x hx)
    exact ⟨h.1,h.2.1⟩
  have he : {x | x ∈ s ∧ invisible c x = ⊥} =
      {x | x ∈ s ∧ invisible (fun z ↦ (F z).fil) x = ⊥} := by
    ext x
    exact and_congr_right fun hx ↦ by rw [(hc x hx).2]
  refine ⟨hc,?_⟩
  rw [he]
  exact immersion_of_discrete_flags ho hh hi

end Positive.PeriodDifferential

#print axioms Positive.PeriodDifferential.immersion_of_discrete_flags
#print axioms Positive.PeriodDifferential.central_immersion_of_discrete_flags

namespace Positive.PathGeneration
open Positive.PeriodDifferential
variable {X V : Type} [TopologicalSpace X] [Plots X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}

/-- Test horizontality only where there are smooth analytic coordinates. -/
def ChartHorizontal (A : Set X) (q : X → Flag M) : Prop :=
  ∀ {n : ℕ} (c : Chart X (Cn n)), ∀ z ∈ c.target, c.symm z ∈ A →
    Horizontal (fun w ↦ (q (c.symm w)).fil) z

/-- Open dense immersion, expressed in every smooth coordinate chart on the atlas. -/
def ChartImmersion (A : Set X) (q : X → Flag M) : Prop :=
  ∀ {n : ℕ} (c : Chart X (Cn n)),
    let s := c.target ∩ c.symm ⁻¹' A
    let f := fun w ↦ (q (c.symm w)).fil
    IsOpen {z | z ∈ s ∧ invisible f z = ⊥} ∧ s ⊆ closure {z | z ∈ s ∧ invisible f z = ⊥}

/-- Local coordinates transport the isolated-fibre test without any
nonsingularity assumption away from the chart. -/
theorem isolated_in_coordinates {P : Type} {A : Set X} {q : X → P}
    (hi : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, q y = q x → y = x) {n : ℕ} (c : Chart X (Cn n))
    (z : Cn n) (hz : z ∈ c.target ∩ c.symm ⁻¹' A) :
    ∀ᶠ w in 𝓝 z, q (c.symm w) = q (c.symm z) → w = z := by
  filter_upwards [(c.symm_regAt hz.1).continuousAt.eventually (hi _ hz.2),
    c.eventually_right_inv hz.1] with w hw he eq
  exact he.symm.trans ((congrArg c (hw eq)).trans (c.right_inv hz.1))

theorem ChartHorizontal.immersion {A : Set X} {q : X → Flag M}
    (hh : ChartHorizontal A q) (ho : IsOpen A)
    (hi : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, q y = q x → y = x) : ChartImmersion A q := by
  intro n c
  have os : IsOpen (c.target ∩ c.symm ⁻¹' A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (c.open_target.mem_nhds hz.1)
      ((c.symm_regAt hz.1).continuousAt.preimage_mem_nhds (ho.mem_nhds hz.2))
  exact immersion_of_discrete_flags (F := q ∘ c.symm) os (fun z hz ↦ hh c z hz.1 hz.2)
    (isolated_in_coordinates hi c)

namespace ComplexAtlas
variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
    {G U B : Type} [Group G] [MulAction G (Flag M)] [TopologicalSpace U] [TopologicalSpace B]

/-- Definition 1.2 in pointwise form. The admissible representatives can be
specified locally, without choosing a covering or an orbit-valued map. The
output fields through `lift` are in the order used by `ChartData.of_window_points`.
The group acting on flags need not act properly discontinuously. -/
theorem periodWindowCharts_of_germs [IsAffine D.U] (W : Window J.source J.target U B)
    (i₀ : J.obj.ratPt) (admissible : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x → Prop)
    (localLift : ∀ x, ∃ L, admissible x L ∧ ChartHorizontal L.dom L.extend)
    (compatible : ∀ i j (L : LiftGerm (Flag M) i) (K : LiftGerm (Flag M) j),
      admissible i L → admissible j K → ∀ r (hi : J.source r ∈ L.dom) (hj : J.target r ∈ K.dom),
        ∃ g : G, g • L.val ⟨J.source r,hi⟩ = K.val ⟨J.target r,hj⟩) :
    ∃ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M)
      (φ : B → Quotient (MulAction.orbitRel G (Flag M))),
      LocallyHolSeparated (Flag M) ∧ (∀ i, IsOpen (A i)) ∧ (∀ i, IsConnected (A i)) ∧
      (∀ x, ∃ i, x ∈ A i) ∧ (∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y) ∧
      (∀ i u, W.obj u ∈ A i → Quotient.mk _ (q i (W.obj u)) = φ (W.base u)) ∧
      i₀ ∈ A i₀ ∧ (∀ i, i ∈ A i) ∧ (∀ i p, IsDiscrete (A i ∩ q i ⁻¹' {p})) ∧
      (∀ i, ∀ x ∈ A i, ∀ᶠ y in 𝓝 x, q i y = q i x → y = x) ∧
      (∀ i, ChartHorizontal (A i) (q i)) ∧ (∀ i, ChartImmersion (A i) (q i)) ∧
      (∀ i j r, J.source r ∈ A i → J.target r ∈ A j →
        ∃ g : G, g • q i (J.source r) = q j (J.target r)) ∧
      (∀ i, ∃ L, admissible i L ∧ A i ⊆ L.dom ∧ q i = L.extend) := by
  choose L hL hh using localLift
  have orb : J.GermOrbits G L := fun i j ↦ compatible i j _ _ (hL i) (hL j)
  obtain ⟨A,q,φ,ho,hc,cover,hol,lift,hd,hi,arrows,h₀,mem,sub,rfl⟩ :=
    J.windowCharts_of_germs W i₀ L orb
  have hor (i) : ChartHorizontal (A i) (L i).extend := by
    intro n c z hz h
    exact hh i c z hz (sub i h)
  exact ⟨A,_,φ,flag_locallyHolSeparated M,ho,hc,cover,hol,lift,h₀,mem,hd,hi,hor,
    fun i ↦ ChartHorizontal.immersion (q := (L i).extend) (hor i) (ho i) (hi i),
    arrows,fun i ↦ ⟨L i,hL i,sub i,rfl⟩⟩

end ComplexAtlas
end Positive.PathGeneration

#print axioms Positive.PathGeneration.ChartHorizontal.immersion
#print axioms Positive.PathGeneration.ComplexAtlas.periodWindowCharts_of_germs

namespace Positive.PathGeneration
variable {P : Type} [TopologicalSpace P] [Plots P]

/-- §4.1. Pull a representative back along a finite morphism (e.g. the
normalization of a closed reduced subatlas followed by its inclusion).
The original lift may have infinite discrete fibres. -/
def LiftGerm.pullbackFinite {X Y : SchFT ℂ} (f : X ⟶ Y) [IsFinite f.hom]
    (x : X.ratPt) (L : LiftGerm P (f.pt x)) : LiftGerm P x := by
  let A : Set X.ratPt := f.pt ⁻¹' L.dom
  let t : A → L.dom := fun z ↦ ⟨f.pt z.val,z.property⟩
  have ht (z : A) : HolAt t z :=
    regAt_subtype.mpr ((f.regAt_pt z.val).comp regAt_subtype_val)
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun z ↦ (ht z).continuousAt
  refine ⟨A,L.isOpen.preimage (f.continuous_pt _),L.mem,L.val ∘ t,
    fun z ↦ (L.hol _).comp (ht z),fun p ↦ ?_⟩
  apply (L.discrete p).preimage' (f := t) ct.continuousOn
  intro y
  have hf : (f.pt ⁻¹' ({y.val} : Set Y.ratPt)).Finite :=
    Set.finite_coe_iff.mp (f.finite_pointsFiber y.val)
  have h : ((Subtype.val : A → X.ratPt) ⁻¹' (f.pt ⁻¹' {y.val})).Finite :=
    hf.preimage Subtype.val_injective.injOn
  exact (h.subset (fun _ hz ↦ congrArg Subtype.val (show t _ = y from hz))).isDiscrete

/-- The totalized representative after finite pullback is literally the
composite. Thus differential tests can be applied to the original formula. -/
theorem LiftGerm.extend_pullbackFinite {X Y : SchFT ℂ} (f : X ⟶ Y) [IsFinite f.hom]
    (x : X.ratPt) (L : LiftGerm P (f.pt x)) :
    (LiftGerm.pullbackFinite f x L).extend = L.extend ∘ f.pt := by
  funext y
  by_cases h : f.pt y ∈ L.dom
  · rw [Function.comp_apply,L.extend_eq h,(LiftGerm.pullbackFinite f x L).extend_eq h]
    rfl
  · have h' : y ∉ (LiftGerm.pullbackFinite f x L).dom := h
    simp only [Function.comp_apply,LiftGerm.extend,dite_eq_right h',dite_eq_right h]
    rfl

/-- Arrow compatibility passes to the finite pullback. Only existence of an
arrow downstairs is needed for each arrow upstairs. -/
theorem ComplexAtlas.GermOrbits.pullbackFinite {S T : Scheme.{0}} {D : Atlas S} {R : Atlas T}
    {J : ComplexAtlas D} {K : ComplexAtlas R} {G : Type} [Group G] [MulAction G P]
    {L : ∀ x : K.obj.ratPt, LiftGerm P x} (orb : K.GermOrbits G L)
    (f : J.obj ⟶ K.obj) [IsFinite f.hom]
    (arrows : ∀ r, ∃ b, K.source b = f.pt (J.source r) ∧ K.target b = f.pt (J.target r)) :
    J.GermOrbits G (fun x ↦ LiftGerm.pullbackFinite f x (L (f.pt x))) := by
  intro i j r hi hj
  obtain ⟨b,hs,ht⟩ := arrows r
  have eq := orb (f.pt i) (f.pt j) b
  rw [hs,ht] at eq
  exact eq hi hj

end Positive.PathGeneration
#print axioms Positive.PathGeneration.LiftGerm.pullbackFinite
#print axioms Positive.PathGeneration.LiftGerm.extend_pullbackFinite
#print axioms Positive.PathGeneration.ComplexAtlas.GermOrbits.pullbackFinite
end
