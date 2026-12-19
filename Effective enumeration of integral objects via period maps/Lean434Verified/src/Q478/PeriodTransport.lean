import Q478.HodgeGlue
import Q478.HodgeDescent

/-!
# Period transport on the centralizer, §4.1

`Span.transport` is an intrinsic locally constant family of algebra equivalences. Its
composition law uses the open source projection, proved for the fibre product of
composable arrows. No local injectivity of a coarse map or common frame is needed.
`Atlas` applies this to the actual intersections of an open cover.
-/

open Filter Topology Set

noncomputable section
namespace Q478.Hodge.PeriodTransport

variable {G D X Y Z R S T P : Type*} [Group G] [MulAction G D]

/-- Composition and the scalar endomorphisms belong to the constant chart fibre. -/
def fibre (K E G : Type*) [CommRing K] [AddCommGroup E] [Module K E] [Group G]
    [DistribMulAction G E] [SMulCommClass G K E] [MulAction G D] (f : X → D) :
    Subalgebra K (Module.End K E) where
  carrier := {u | commutesWith (chartFixers G f) u}
  add_mem' := by
    intro u v hu hv g hg x
    exact (congrArg₂ (· + ·) (hu g hg x) (hv g hg x)).trans (smul_add g (u x) (v x)).symm
  mul_mem' := by
    intro u v hu hv g hg x
    exact (congrArg u (hv g hg x)).trans (hu g hg (v x))
  algebraMap_mem' := by
    intro c g _ x
    exact (smul_comm g c x).symm

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace P]
  {f : X → D} {m : Y → D} {t : Z → D}

/-- An open span between two charts, with changes only given as germs. No compatibility
between the choices of group elements is required. -/
structure Span (G : Type*) [Group G] [MulAction G D] (f : X → D) (m : Y → D)
    (R : Type*) [TopologicalSpace R] where
  src : R → X
  tgt : R → Y
  src_open : IsOpenMap src
  tgt_open : IsOpenMap tgt
  src_cont : chartContinuation G f
  tgt_cont : chartContinuation G m
  changes : ∀ r : R, ∃ g : G, ∀ᶠ y in 𝓝 r, g • f (src y) = m (tgt y)

namespace Span

/-- Obtain germs from countability, pointwise orbits and the identity principle on
connected open subsets of the arrow space. The arrow space may be disconnected. -/
def ofOrbit [Countable G] [TopologicalSpace D] [T2Space D] [BaireSpace R]
    [LocallyConnectedSpace R] (p : R → X) (q : R → Y) (hp : IsOpenMap p) (hq : IsOpenMap q)
    (hf : chartContinuation G f) (hm : chartContinuation G m)
    (hs : ∀ g : G, Continuous (fun r ↦ g • f (p r))) (ht : Continuous (m ∘ q))
    (orbit : ∀ r, ∃ g : G, g • f (p r) = m (q r))
    (extend : ∀ (g : G) (V W : Set R), IsOpen V → IsConnected V → IsOpen W → W.Nonempty →
      W ⊆ V → EqOn (fun r ↦ g • f (p r)) (m ∘ q) W →
      EqOn (fun r ↦ g • f (p r)) (m ∘ q) V) : Span G f m R where
  src := p
  tgt := q
  src_open := hp
  tgt_open := hq
  src_cont := hf
  tgt_cont := hm
  changes r := by
    obtain ⟨V, ⟨ho, hr, hc⟩, _⟩ :=
      (LocallyConnectedSpace.open_connected_basis r).mem_iff.mp univ_mem
    let _ : Nonempty V := ⟨⟨r, hr⟩⟩
    let _ : BaireSpace V := ho.baireSpace
    obtain ⟨g, W, hw, hn, he⟩ := exists_open_change
      (source := fun g : G ↦ fun y : V ↦ g • f (p y.val)) (target := fun y : V ↦ m (q y.val))
      (fun g ↦ (hs g).comp continuous_subtype_val) (ht.comp continuous_subtype_val)
      (fun y ↦ orbit y.val)
    refine ⟨g, (ho.eventually_mem hr).mono (fun y hy ↦ ?_)⟩
    apply extend g V (Subtype.val '' W) ho hc (ho.isOpenMap_subtype_val W hw)
      (hn.image _) (fun _ ⟨z, _, e⟩ ↦ e ▸ z.property) _ hy
    rintro _ ⟨z, hz, rfl⟩
    exact he hz

variable (K E : Type*) [CommRing K] [AddCommGroup E] [Module K E]
  [DistribMulAction G E] [SMulCommClass G K E] (A : Span G f m R)

private theorem fixers {r : R} {g : G} (hg : ∀ᶠ y in 𝓝 r, g • f (A.src y) = m (A.tgt y))
    (k : G) : g⁻¹ * k * g ∈ chartFixers G f ↔ k ∈ chartFixers G m := by
  obtain ⟨V, hv, ho, hr⟩ := mem_nhds_iff.mp hg
  let _ : Nonempty V := ⟨⟨r, hr⟩⟩
  exact chartFixers_conjugate A.src_cont A.tgt_cont (A.src_open.domRestrict ho)
    (A.tgt_open.domRestrict ho) (fun y ↦ hv y.property) k

/-- Conjugation preserves the unit, multiplication and scalars, including on the
restricted endomorphism spaces. -/
def byChange {r : R} {g : G} (hg : ∀ᶠ y in 𝓝 r, g • f (A.src y) = m (A.tgt y)) :
    fibre K E G f ≃ₐ[K] fibre K E G m where
  toEquiv := linearCentralTransport (R := K) (V := E) (H := chartFixers G f)
    (K := chartFixers G m) g (fun k hk ↦ (A.fixers hg k).mpr hk) (by
      intro k hk
      apply (A.fixers hg _).mp
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using hk)
  map_add' := by
    intro u v
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact smul_add g (u.val (g⁻¹ • x)) (v.val (g⁻¹ • x))
  map_mul' := by
    intro u v
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • u.val (v.val (g⁻¹ • x)) = g • u.val (g⁻¹ • g • v.val (g⁻¹ • x))
    rw [inv_smul_smul]
  commutes' := by
    intro c
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • c • (g⁻¹ • x) = c • x
    rw [smul_comm g c, smul_inv_smul]

/-- The **algebra equivalences** agree for different germs above the same arrow. -/
theorem byChange_eq {r : R} {g b : G}
    (hg : ∀ᶠ y in 𝓝 r, g • f (A.src y) = m (A.tgt y))
    (hb : ∀ᶠ y in 𝓝 r, b • f (A.src y) = m (A.tgt y)) :
    A.byChange K E hg = A.byChange K E hb := by
  obtain ⟨V, hv, ho, hr⟩ := mem_nhds_iff.mp (hg.and hb)
  let _ : Nonempty V := ⟨⟨r, hr⟩⟩
  have h : b⁻¹ * g ∈ chartFixers G f := change_ratio_fixes A.src_cont
    (A.src_open.domRestrict ho) (fun y ↦ (hv y.property).1.trans (hv y.property).2.symm)
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact congrFun (conjugateMap_eq h (T := u.val) u.property) x

/-- The actual locally constant transition, defined without a common trivializing frame. -/
def transport : LocallyConstant R (fibre K E G f ≃ₐ[K] fibre K E G m) :=
  ⟨fun r ↦ A.byChange K E (A.changes r).choose_spec, by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    filter_upwards [(A.changes r).choose_spec.eventually_nhds] with y hy
    exact A.byChange_eq K E (A.changes y).choose_spec hy⟩

theorem transport_apply {r : R} {g : G}
    (hg : ∀ᶠ y in 𝓝 r, g • f (A.src y) = m (A.tgt y)) (u : fibre K E G f) :
    (A.transport K E r u).val = conjugateLinear g u.val := by
  have h : A.transport K E r = A.byChange K E hg :=
    A.byChange_eq K E (A.changes r).choose_spec hg
  rw [h]
  rfl

/-- Pull back the three germs to a chart of composable arrows. Only its map to the
source needs to be open. The comparison of the three legs is local at the given pair. -/
theorem cocycle (B : Span G m t S) (C : Span G f t T)
    {a : P → R} {b : P → S} {c : P → T} {z : P}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hc : ContinuousAt c z)
    (ho : IsOpenMap (A.src ∘ a)) (hs : A.src ∘ a =ᶠ[𝓝 z] C.src ∘ c)
    (hm : A.tgt ∘ a =ᶠ[𝓝 z] B.src ∘ b) (ht : B.tgt ∘ b =ᶠ[𝓝 z] C.tgt ∘ c) :
    (A.transport K E (a z)).trans (B.transport K E (b z)) = C.transport K E (c z) := by
  obtain ⟨g, hg⟩ := A.changes (a z)
  obtain ⟨h, hh⟩ := B.changes (b z)
  obtain ⟨k, hk⟩ := C.changes (c z)
  have he : ∀ᶠ y in 𝓝 z, h • (g • f (A.src (a y))) = k • f (A.src (a y)) := by
    filter_upwards [ha.eventually hg, hb.eventually hh, hc.eventually hk, hs, hm, ht]
      with y eg eh ek es em et
    simp only [Function.comp_apply] at es em et
    rw [eg, em, eh, et, es, ek]
  obtain ⟨V, hv, hvOpen, hz⟩ := mem_nhds_iff.mp he
  let _ : Nonempty V := ⟨⟨z, hz⟩⟩
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  rw [AlgEquiv.trans_apply, B.transport_apply K E hh, A.transport_apply K E hg,
    C.transport_apply K E hk]
  apply LinearMap.ext
  intro x
  exact congrFun (conjugate_chart_cocycle A.src_cont (ho.domRestrict hvOpen)
    (a := g) (b := h) (c := k) (fun y ↦ hv y.property) (T := u.val) u.property) x

/-- The space of composable pairs with the subspace topology from the product. -/
abbrev Pairs (B : Span G m t S) := {p : R × S // A.tgt p.1 = B.src p.2}

/-- Base change of the second open source projection along the first target. -/
theorem pairs_fst_open (B : Span G m t S) (h : Continuous A.tgt) :
    IsOpenMap (fun p : A.Pairs B ↦ p.val.1) := by
  intro U hU
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨⟨r, s⟩, hrs⟩, hmem, rfl⟩
  obtain ⟨W, Z, hw, hz, hrw, hsz, hsub⟩ := isOpen_prod_iff.mp hv r s hmem
  have he : A.tgt r ∈ B.src '' Z := ⟨s, hsz, hrs.symm⟩
  refine mem_of_superset ((hw.inter ((B.src_open Z hz).preimage h)).mem_nhds ⟨hrw, he⟩) ?_
  rintro r' ⟨hr', s', hs', heq⟩
  exact ⟨⟨(r', s'), heq.symm⟩, hsub ⟨hr', hs'⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- On the actual fibre product there is no openness assumption on the composition
map or on the projection from composable pairs. The endpoint identities suffice as germs. -/
theorem pair_cocycle (B : Span G m t S) (C : Span G f t T) (h : Continuous A.tgt)
    {c : A.Pairs B → T} {z : A.Pairs B} (hc : ContinuousAt c z)
    (hs : ∀ᶠ p in 𝓝 z, A.src p.val.1 = C.src (c p))
    (ht : ∀ᶠ p in 𝓝 z, B.tgt p.val.2 = C.tgt (c p)) :
    (A.transport K E z.val.1).trans (B.transport K E z.val.2) = C.transport K E (c z) :=
  A.cocycle K E B C (P := A.Pairs B) (a := fun p ↦ p.val.1) (b := fun p ↦ p.val.2)
    (c := c) (z := z)
    continuous_subtype_val.fst.continuousAt continuous_subtype_val.snd.continuousAt hc
    (A.src_open.comp (A.pairs_fst_open B h)) hs (Eventually.of_forall fun p ↦ p.property) ht

end Span

/-- Local lifts into a period space on an open cover. `extend` is the analytic identity
principle for the two maps on a connected open, also used with `i = j`. -/
structure Atlas (G X D I : Type*) [Group G] [MulAction G D] [TopologicalSpace X]
    [TopologicalSpace D] where
  U : I → Set X
  lift : I → X → D
  cover : ∀ x, ∃ i, x ∈ U i
  isOpen : ∀ i, IsOpen (U i)
  connected : ∀ i, IsConnected (U i)
  translates : ∀ i (g : G), ContinuousOn (fun x ↦ g • lift i x) (U i)
  orbit : ∀ i j x, x ∈ U i → x ∈ U j → ∃ g : G, g • lift i x = lift j x
  extend : ∀ i j (g : G) (V W : Set X), V ⊆ U i ∩ U j → IsOpen V → IsConnected V →
    IsOpen W → W.Nonempty → W ⊆ V → EqOn (fun x ↦ g • lift i x) (lift j) W →
    EqOn (fun x ↦ g • lift i x) (lift j) V

namespace Atlas

variable {I : Type*}

/-- In normed analytic coordinates there is no extension or stabilizer hypothesis.
The translates need only be analytic on each chart. -/
def ofAnalytic {𝕜 L F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MulAction G F] (U : I → Set L) (f : I → L → F) (cover : ∀ x, ∃ i, x ∈ U i)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (ha : ∀ i (g : G), AnalyticOnNhd 𝕜 (fun x ↦ g • f i x) (U i))
    (orbit : ∀ i j x, x ∈ U i → x ∈ U j → ∃ g : G, g • f i x = f j x) : Atlas G L F I where
  U := U
  lift := f
  cover := cover
  isOpen := ho
  connected := hc
  translates i g := (ha i g).continuousOn
  orbit := orbit
  extend i j g V W hsub _ hv hw hn hWV he := by
    obtain ⟨x, hx⟩ := hn
    have hj : AnalyticOnNhd 𝕜 (f j) (U j) := by simpa only [one_smul] using ha j 1
    exact ((ha i g).mono (hsub.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
      (hj.mono (hsub.trans inter_subset_right)) hv.isPreconnected (hWV hx)
      ((hw.eventually_mem hx).mono (fun _ hy ↦ he hy))

variable [TopologicalSpace D] (A : Atlas G X D I)

/-- Each chart is regarded as a space in its own right. -/
def period (i : I) : A.U i → D := (A.U i).domRestrict (A.lift i)

theorem continuation (i : I) : chartContinuation G (A.period i) := by
  intro g W hw hn he x
  apply A.extend i i g (A.U i) (Subtype.val '' W) (fun _ h ↦ ⟨h, h⟩)
    (A.isOpen i) (A.connected i) ((A.isOpen i).isOpenMap_subtype_val W hw)
    (hn.image _) (fun _ ⟨y, _, e⟩ ↦ e ▸ y.property) _ x.property
  rintro _ ⟨y, hy, rfl⟩
  exact he y hy

/-- The projection from the disjoint union of chart domains. -/
def projection (a : Σ i, A.U i) : X := a.2.val

theorem projection_surjective : Function.Surjective A.projection := by
  intro x
  obtain ⟨i, hi⟩ := A.cover x
  exact ⟨⟨i, x, hi⟩, rfl⟩

variable [Countable G] [BaireSpace X] [LocallyConnectedSpace X] [T2Space D]

/-- The two inclusions of the actual overlap, with changes derived from pointwise orbits. -/
def overlap (i j : I) : Span G (A.period i) (A.period j) ↥(A.U i ∩ A.U j) := by
  let O := A.U i ∩ A.U j
  have ho : IsOpen O := (A.isOpen i).inter (A.isOpen j)
  letI : BaireSpace O := ho.baireSpace
  letI : LocallyConnectedSpace O := ho.locallyConnectedSpace
  have hj : ContinuousOn (A.lift j) (A.U j) := by simpa only [one_smul] using A.translates j 1
  refine Span.ofOrbit (inclusion inter_subset_left) (inclusion inter_subset_right)
    (ho.isOpenMap_inclusion _) (ho.isOpenMap_inclusion _) (A.continuation i) (A.continuation j)
    (fun g ↦ continuousOn_iff_continuous_domRestrict.mp ((A.translates i g).mono inter_subset_left))
    (continuousOn_iff_continuous_domRestrict.mp (hj.mono inter_subset_right))
    (fun r ↦ A.orbit i j r.val r.property.1 r.property.2) ?_
  intro g V W hv hc hw hn hWV he y hy
  apply A.extend i j g (Subtype.val '' V) (Subtype.val '' W)
    (fun _ ⟨z, _, e⟩ ↦ e ▸ z.property) (ho.isOpenMap_subtype_val V hv)
    (hc.image _ continuous_subtype_val.continuousOn) (ho.isOpenMap_subtype_val W hw)
    (hn.image _) (image_mono hWV) _ (mem_image_of_mem _ hy)
  rintro _ ⟨z, hz, rfl⟩
  exact he hz

variable (K E : Type*) [CommRing K] [AddCommGroup E] [Module K E]
  [DistribMulAction G E] [SMulCommClass G K E]

/-- Untwisted coordinate changes, including for a disconnected overlap. -/
def transition (i j : I) : LocallyConstant ↥(A.U i ∩ A.U j)
    (fibre K E G (A.period i) ≃ₐ[K] fibre K E G (A.period j)) :=
  (A.overlap i j).transport K E

/-- A representative on an ambient neighbourhood, even when the intersection
has several components. -/
theorem transition_germ (i j : I) {x : X} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    ∃ g : G, (∀ᶠ y in 𝓝 x, g • A.lift i y = A.lift j y) ∧
      ∀ u, (A.transition K E i j ⟨x, hi, hj⟩ u).val = conjugateLinear g u.val := by
  obtain ⟨g, hg⟩ := (A.overlap i j).changes ⟨x, hi, hj⟩
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hg
  have hopen := ((A.isOpen i).inter (A.isOpen j)).isOpenMap_subtype_val V ho
  refine ⟨g, ?_, (A.overlap i j).transport_apply K E hg⟩
  filter_upwards [hopen.eventually_mem (mem_image_of_mem _ hx)] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact hv hz

/-- An arrow chart over the same base germ gives the Čech transition, independently
of the arrow. This applies to local sheets of an étale atlas over the smooth open,
where both chart domains are identified with opens in the base. -/
theorem arrow_eq_transition {i j : I} (B : Span G (A.period i) (A.period j) R)
    (r : R) (hs : ContinuousAt B.src r)
    (hb : ∀ᶠ y in 𝓝 r, (B.src y).val = (B.tgt y).val) :
    B.transport K E r = A.transition K E i j
      ⟨(B.src r).val, (B.src r).property, hb.self_of_nhds.symm ▸ (B.tgt r).property⟩ := by
  obtain ⟨g, hg, hu⟩ := A.transition_germ K E i j (B.src r).property
    (hb.self_of_nhds.symm ▸ (B.tgt r).property)
  have hs' : ContinuousAt (fun y ↦ (B.src y).val) r := continuous_subtype_val.continuousAt.comp hs
  have h : ∀ᶠ y in 𝓝 r, g • A.period i (B.src y) = A.period j (B.tgt y) := by
    filter_upwards [hb, hs'.eventually hg] with y hy he
    exact he.trans (congrArg (A.lift j) hy)
  exact AlgEquiv.ext fun u ↦ Subtype.ext ((B.transport_apply K E h u).trans (hu u).symm)

/-- Changing both endpoint charts commutes with arrow transport. The four fibres
may differ. The two spans need only describe the same endpoint germs. -/
theorem arrow_square {i j i' j' : I} (B : Span G (A.period i) (A.period j) R)
    (C : Span G (A.period i') (A.period j') R) (r : R)
    (hs : ContinuousAt B.src r) (ht : ContinuousAt B.tgt r)
    (hsrc : ∀ᶠ y in 𝓝 r, (B.src y).val = (C.src y).val)
    (htgt : ∀ᶠ y in 𝓝 r, (B.tgt y).val = (C.tgt y).val) :
    (A.transition K E i i' ⟨(B.src r).val, (B.src r).property,
      hsrc.self_of_nhds.symm ▸ (C.src r).property⟩).trans (C.transport K E r) =
    (B.transport K E r).trans (A.transition K E j j' ⟨(B.tgt r).val, (B.tgt r).property,
      htgt.self_of_nhds.symm ▸ (C.tgt r).property⟩) := by
  obtain ⟨g, hg, hgu⟩ := A.transition_germ K E i i' (B.src r).property
    (hsrc.self_of_nhds.symm ▸ (C.src r).property)
  obtain ⟨k, hk, hku⟩ := A.transition_germ K E j j' (B.tgt r).property
    (htgt.self_of_nhds.symm ▸ (C.tgt r).property)
  obtain ⟨b, hb⟩ := B.changes r
  obtain ⟨c, hc⟩ := C.changes r
  have hs' : ContinuousAt (fun y ↦ (B.src y).val) r := continuous_subtype_val.continuousAt.comp hs
  have ht' : ContinuousAt (fun y ↦ (B.tgt y).val) r := continuous_subtype_val.continuousAt.comp ht
  have he : ∀ᶠ y in 𝓝 r,
      (c * g) • A.period i (B.src y) = (k * b) • A.period i (B.src y) := by
    filter_upwards [hs'.eventually hg, ht'.eventually hk, hb, hc, hsrc, htgt]
      with y eg ek eb ec es et
    change b • A.lift i (B.src y).val = A.lift j (B.tgt y).val at eb
    change c • A.lift i' (C.src y).val = A.lift j' (C.tgt y).val at ec
    change (c * g) • A.lift i (B.src y).val = (k * b) • A.lift i (B.src y).val
    rw [mul_smul, mul_smul, eg, eb, ek, es, ec, et]
  obtain ⟨V, hv, ho, hr⟩ := mem_nhds_iff.mp he
  let _ : Nonempty V := ⟨⟨r, hr⟩⟩
  have h : (k * b)⁻¹ * (c * g) ∈ chartFixers G (A.period i) :=
    change_ratio_fixes B.src_cont (B.src_open.domRestrict ho) (fun y ↦ hv y.property)
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, C.transport_apply K E hc, hgu,
    hku, B.transport_apply K E hb]
  apply LinearMap.ext
  intro v
  change conjugateMap c (conjugateMap g u.val) v = conjugateMap k (conjugateMap b u.val) v
  simpa only [conjugateMap, mul_inv_rev, mul_smul] using
    congrFun (conjugateMap_eq h (T := u.val) u.property) v

theorem diagonal (i : I) (x : X) (hi : x ∈ A.U i) :
    A.transition K E i i ⟨x, hi, hi⟩ = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  have e := (A.overlap i i).transport_apply K E (r := ⟨x, hi, hi⟩) (g := 1)
    (Eventually.of_forall (fun _ ↦ one_smul G _)) u
  refine e.trans ?_
  apply LinearMap.ext
  intro v
  change conjugateMap (1 : G) u.val v = u.val v
  simp [conjugateMap]

set_option maxHeartbeats 800000 in
/-- The Čech identity holds on the entire triple intersection as an equality of maps
between the three potentially different centralizer algebras. -/
theorem triple (i j k : I) (x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) (hk : x ∈ A.U k) :
    (A.transition K E i j ⟨x, hi, hj⟩).trans (A.transition K E j k ⟨x, hj, hk⟩) =
      A.transition K E i k ⟨x, hi, hk⟩ := by
  let V := A.U i ∩ A.U j ∩ A.U k
  have hv : IsOpen V := ((A.isOpen i).inter (A.isOpen j)).inter (A.isOpen k)
  have ij : V ⊆ A.U i ∩ A.U j := inter_subset_left
  have jk : V ⊆ A.U j ∩ A.U k := fun _ h ↦ ⟨h.1.2, h.2⟩
  have ik : V ⊆ A.U i ∩ A.U k := fun _ h ↦ ⟨h.1.1, h.2⟩
  exact (A.overlap i j).cocycle K E (A.overlap j k) (A.overlap i k)
    (a := inclusion ij) (b := inclusion jk) (c := inclusion ik)
    (z := (⟨x, ⟨hi, hj⟩, hk⟩ : V)) (continuous_inclusion ij).continuousAt
    (continuous_inclusion jk).continuousAt (continuous_inclusion ik).continuousAt
    ((A.overlap i j).src_open.comp (hv.isOpenMap_inclusion ij))
    EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl

/-- Supply the pointwise descent interface of `HodgeDescent` on the Čech groupoid.
Both `chain` and `inertia` are consequences of the lift data. -/
def descent : AtlasTransport A.projection (fun a ↦ ↥(fibre K E G (A.period a.1)))
    (fun a b ↦ PLift (A.projection a = A.projection b)) where
  lift h := ⟨⟨h⟩⟩
  reverse h := ⟨h.down.symm⟩
  compose h k := ⟨h.down.trans k.down⟩
  move {a b} h := (A.transition K E a.1 b.1
    ⟨a.2.val, a.2.property, (show a.2.val = b.2.val from h.down).symm ▸ b.2.property⟩).toEquiv
  chain := by
    rintro ⟨i, x, hi⟩ ⟨j, y, hj⟩ ⟨k, z, hk⟩ ⟨h⟩ ⟨h'⟩ u
    change x = y at h
    change y = z at h'
    subst y
    subst z
    exact (DFunLike.congr_fun (A.triple K E i j k x hi hj hk) u).symm
  inertia := by
    rintro ⟨i, x, hi⟩ _ u
    exact DFunLike.congr_fun (A.diagonal K E i x hi) u

/-- Trivialization of the compatible-tuple fibre over one chart. -/
def coordinates (i : I) (x : A.U i) :
    (A.descent K E).descended x.val ≃ fibre K E G (A.period i) :=
  (A.descent K E).evaluate ⟨i, x⟩

theorem coordinates_change (i j : I) (x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j)
    (v : (A.descent K E).descended x) :
    A.transition K E i j ⟨x, hi, hj⟩ (A.coordinates K E i ⟨x, hi⟩ v) =
      A.coordinates K E j ⟨x, hj⟩ v :=
  v.property ⟨⟨i, x, hi⟩, rfl⟩ ⟨⟨j, x, hj⟩, rfl⟩

/-- A constant in any chart determines a section locally constant in every other chart. -/
theorem local_section (i : I) (u : fibre K E G (A.period i)) :
    ∃ σ : ∀ x : A.U i, (A.descent K E).descended x.val,
      (∀ x, A.coordinates K E i x (σ x) = u) ∧
      ∀ j, IsLocallyConstant (fun x : ↥(A.U i ∩ A.U j) ↦
        A.coordinates K E j ⟨x.val, x.property.2⟩ (σ ⟨x.val, x.property.1⟩)) := by
  refine ⟨fun x ↦ (A.coordinates K E i x).symm u, fun x ↦ Equiv.apply_symm_apply _ _, ?_⟩
  intro j
  convert ((A.transition K E i j).map (fun e ↦ e u)).isLocallyConstant using 1
  funext x
  rw [← A.coordinates_change K E i j x.val x.property.1 x.property.2, Equiv.apply_symm_apply]
  rfl

/-- Compatible chart sections glue uniquely as sections of the descended fibres. -/
theorem glue (s : ∀ i, LocallyConstant (A.U i) (fibre K E G (A.period i)))
    (compat : ∀ i j x (hi : x ∈ A.U i) (hj : x ∈ A.U j),
      A.transition K E i j ⟨x, hi, hj⟩ (s i ⟨x, hi⟩) = s j ⟨x, hj⟩) :
    ∃! σ : ∀ x, (A.descent K E).descended x,
      ∀ i (x : A.U i), A.coordinates K E i x (σ x.val) = s i x := by
  choose a ha using A.cover
  let σ := fun x ↦ (A.coordinates K E (a x) ⟨x, ha x⟩).symm (s (a x) ⟨x, ha x⟩)
  refine ⟨σ, ?_, ?_⟩
  · intro i x
    rw [← A.coordinates_change K E (a x.val) i x.val (ha _) x.property]
    exact (congrArg (A.transition K E (a x.val) i ⟨x.val, ha _, x.property⟩)
      (Equiv.apply_symm_apply _ _)).trans (compat _ _ _ _ _)
  · intro τ hτ
    funext x
    exact (A.coordinates K E (a x) ⟨x, ha x⟩).eq_symm_apply.mpr (hτ (a x) ⟨x, ha x⟩)

end Atlas
end Q478.Hodge.PeriodTransport
end
