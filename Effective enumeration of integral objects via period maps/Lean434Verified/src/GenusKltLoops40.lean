import GenusCollision40

/-!
# §6.1. Counting identifications on an actual resolution fibre

In a finite closed parametrization of a connected fibre, mark source points
so that the map from the disjoint union is injective off the marked points.
In particular an ordinary multiple point with `m` preimages costs `m - 1`,
not one per pair, and a self-identification is *not* free. If there are fewer
marks than components, the fibre nerve fills. No rooted tree, ordering of the
components, or null-homotopy of the fibre loops is part of this test.

For higher-dimensional gluings one may instead count connected strata
spanning the incident branches at each point. The last section propagates
an obstruction, with a prescribed prime, through a centre of bounded
codimension. Neither counting condition is asserted to follow from klt.
-/
noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover Q478.Res.Glue.FibreNerve
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000

namespace Positive.TheoremSix.KltDescent

section Counting
open private Move.reverse from ResolutionLoops
variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, TopologicalSpace (B i)]
    {Y : Type} {f : ∀ i, B i → Y}

/-- A cut of the vertices must be crossed by one of the labelled edges.
If there are fewer edges than vertices, we can simultaneously reduce every
labelled edge to the chosen words. In particular parallel edges and loops
cannot be counted as if they were just one edge of a simple graph. -/
private theorem span_edges {E : Type} (s : Finset E) (a b : E → Σ i, B i)
    (lab : ∀ e, f (a e).1 (a e).2 = f (b e).1 (b e).2)
    (cut : ∀ u : Finset ι, u.Nonempty → u ≠ Finset.univ → ∃ e ∈ s,
      ((a e).1 ∈ u ∧ (b e).1 ∉ u) ∨ ((b e).1 ∈ u ∧ (a e).1 ∉ u))
    (small : s.card < Fintype.card ι) :
    ∃ r : ι, ∃ p : ∀ i, FibreNerve.Walk f r i, ∀ e ∈ s,
      Move ((p (a e).1).step (a e).2 (b e).2 (lab e)) (p (b e).1) := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt small)
  let R := Finset.univ.filter fun i ↦ Nonempty (FibreNerve.Walk f r i)
  have reach (i : ι) : i ∈ R ↔ Nonempty (FibreNerve.Walk f r i) := by simp [R]
  have all : R = Finset.univ := by
    by_contra bad
    obtain ⟨e,_,h|h⟩ := cut R ⟨r,(reach r).mpr ⟨.nil⟩⟩ bad
    · obtain ⟨w⟩ := (reach _).mp h.1
      exact h.2 ((reach _).mpr ⟨w.step (a e).2 (b e).2 (lab e)⟩)
    · obtain ⟨w⟩ := (reach _).mp h.1
      exact h.2 ((reach _).mpr ⟨w.step (b e).2 (a e).2 (lab e).symm⟩)
  let Good (u : Finset ι) : Prop := u.Nonempty ∧ ∃ t : Finset E, t ⊆ s ∧
    t.card + 1 = u.card ∧ ∃ p : ∀ i, FibreNerve.Walk f r i, ∀ e ∈ t,
      (a e).1 ∈ u ∧ (b e).1 ∈ u ∧
      Move ((p (a e).1).step (a e).2 (b e).2 (lab e)) (p (b e).1)
  let candidates := Finset.univ.filter Good
  have start : Good {r} := by
    refine ⟨Finset.singleton_nonempty _,∅,Finset.empty_subset _,by simp,
      fun i ↦ Classical.choice ((reach i).mp (by rw [all]; simp)),?_⟩
    simp
  obtain ⟨u,hu,maxu⟩ := candidates.exists_max_image Finset.card
    ⟨{r},Finset.mem_filter.mpr ⟨Finset.mem_univ _,start⟩⟩
  obtain ⟨ne,t,sub,card,p,hp⟩ := (Finset.mem_filter.mp hu).2
  have full : u = Finset.univ := by
    by_contra bad
    obtain ⟨e,he,cross⟩ := cut u ne bad
    have fresh : e ∉ t := by
      intro mem
      obtain ⟨ha,hb,_⟩ := hp e mem
      exact cross.elim (fun h ↦ h.2 hb) (fun h ↦ h.2 ha)
    have extend (j : ι) (nj : j ∉ u) (w : FibreNerve.Walk f r j)
        (ha : (a e).1 ∈ insert j u) (hb : (b e).1 ∈ insert j u)
        (hm : Move (((Function.update p j w) (a e).1).step (a e).2 (b e).2 (lab e))
          (Function.update p j w (b e).1)) : False := by
      have good : Good (insert j u) := by
        refine ⟨Finset.insert_nonempty _ _,insert e t,Finset.insert_subset he sub,?_,
          Function.update p j w,?_⟩
        · rw [Finset.card_insert_of_notMem fresh,Finset.card_insert_of_notMem nj,card]
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact ⟨ha,hb,hm⟩
        obtain ⟨ha',hb',hm'⟩ := hp k hk
        refine ⟨Finset.mem_insert_of_mem ha',Finset.mem_insert_of_mem hb',?_⟩
        rw [Function.update_of_ne (show (a k).1 ≠ j from fun h ↦ nj (h ▸ ha')),
          Function.update_of_ne (show (b k).1 ≠ j from fun h ↦ nj (h ▸ hb'))]
        exact hm'
      have bound := maxu (insert j u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)
      rw [Finset.card_insert_of_notMem nj] at bound
      exact Nat.not_succ_le_self _ bound
    rcases cross with ⟨ha,hb⟩|⟨hb,ha⟩
    · refine extend _ hb ((p _).step (a e).2 (b e).2 (lab e))
        (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self ..) ?_
      rw [Function.update_self, Function.update_of_ne
        (show (a e).1 ≠ (b e).1 from fun h ↦ hb (h ▸ ha))]
      exact .refl _
    · refine extend _ ha ((p _).step (b e).2 (a e).2 (lab e).symm)
        (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hb) ?_
      rw [Function.update_self, Function.update_of_ne
        (show (b e).1 ≠ (a e).1 from fun h ↦ ha (h ▸ hb))]
      exact Move.reverse (.refl _)
  rw [full,Finset.card_univ] at card
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  exact ⟨r,p,fun e he ↦ (hp e (eq.symm ▸ he)).2.2⟩

variable [TopologicalSpace Y] {K : Set Y}

/-- Connectedness supplies all cuts of the *actual* finite family. -/
private theorem cut_images (pieces : Pieces f) (cover : K = ⋃ i, range (f i))
    (conn : _root_.IsConnected K) (u : Finset ι) (hu : u.Nonempty) (nu : u ≠ Finset.univ) :
    ∃ i ∈ u, ∃ j ∉ u, ∃ x : B i, ∃ y : B j, f i x = f j y := by
  classical
  let D (v : Finset ι) := ⋃ i ∈ v, range (f i)
  have cl (v : Finset ι) : IsClosed (D v) :=
    isClosed_biUnion_finset fun i _ ↦ (pieces.closed i).isClosed_range
  have meet (v : Finset ι) (hv : v.Nonempty) : (K ∩ D v).Nonempty := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨x,_⟩ := (pieces.assembly i).connected.nonempty
    rw [cover]
    exact ⟨f i x,mem_iUnion.mpr ⟨i,mem_range_self x⟩,mem_iUnion₂.mpr ⟨i,hi,mem_range_self x⟩⟩
  have uc : uᶜ.Nonempty := by
    by_contra h
    exact nu (Finset.eq_univ_of_forall fun i ↦ by
      by_contra hi
      exact h ⟨i,Finset.mem_compl.mpr hi⟩)
  have sub : K ⊆ D u ∪ D uᶜ := by
    rw [cover]
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases h : i ∈ u
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hi⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr h,hi⟩)
  obtain ⟨z,_,ha,hb⟩ := isPreconnected_closed_iff.mp conn.2 _ _ (cl u) (cl uᶜ) sub
    (meet u hu) (meet _ uc)
  obtain ⟨i,hi,x,hx⟩ := mem_iUnion₂.mp ha
  obtain ⟨j,hj,y,hy⟩ := mem_iUnion₂.mp hb
  exact ⟨i,hi,j,Finset.mem_compl.mp hj,x,y,hx.trans hy.symm⟩

/-- Pick a single representative above each target point, retaining the
unmarked point whenever one exists. -/
private theorem retain_unmarked {D H : Type} (F : D → H) (s : Finset D)
    (hinj : InjOn F (s : Set D)ᶜ) :
    ∃ q : D → D, (∀ a, F a = F (q a)) ∧ (∀ a b, F a = F b → q a = q b) ∧
      ∀ a, a ∉ s → a = q a := by
  classical
  have select (y : range F) : ∃ z : D, F z = y.val ∧ (∀ w, F w = y.val → w ∉ s → w = z) := by
    by_cases h : ∃ w, F w = y.val ∧ w ∉ s
    · obtain ⟨z,eq,nz⟩ := h
      exact ⟨z,eq,fun w hw nw ↦ hinj nw nz (hw.trans eq.symm)⟩
    obtain ⟨z,eq⟩ := y.property
    exact ⟨z,eq,fun w hw nw ↦ (h ⟨w,hw,nw⟩).elim⟩
  choose r hr fix using select
  exact ⟨fun a ↦ r (rangeFactorization F a),fun a ↦ (hr (rangeFactorization F a)).symm,
    fun _ _ e ↦ congrArg r (Subtype.ext e),fun a ↦ fix (rangeFactorization F a) a rfl⟩

/-- Numerical filling criterion for closed parametrizations. The budget is
counted on the disjoint union, so several branches through the same point
are allowed, and one cannot overlook identifications within a branch. -/
theorem filled_of_few_marks (pieces : Pieces f) (cover : K = ⋃ i, range (f i))
    (conn : _root_.IsConnected K) (s : Finset (Σ i, B i))
    (inj : InjOn (fun z : Σ i, B i ↦ f z.1 z.2) (s : Set (Σ i, B i))ᶜ)
    (small : s.card < Fintype.card ι) : Filled f := by
  classical
  let F := fun z : Σ i, B i ↦ f z.1 z.2
  obtain ⟨q,hq,same,fix⟩ := retain_unmarked F s inj
  have cut (u : Finset ι) (hu : u.Nonempty) (nu : u ≠ Finset.univ) :
      ∃ e ∈ s, (e.1 ∈ u ∧ (q e).1 ∉ u) ∨ ((q e).1 ∈ u ∧ e.1 ∉ u) := by
    obtain ⟨i,hi,j,hj,x,y,eq⟩ := cut_images pieces cover conn u hu nu
    let a : Σ i, B i := ⟨i,x⟩
    let b : Σ i, B i := ⟨j,y⟩
    have eq' := same a b eq
    by_cases h : (q a).1 ∈ u
    · rw [eq'] at h
      refine ⟨b,?_,Or.inr ⟨h,hj⟩⟩
      by_contra n
      rw [← fix b n] at h
      exact hj h
    refine ⟨a,?_,Or.inl ⟨hi,h⟩⟩
    by_contra n
    rw [← fix a n] at h
    exact h hi
  obtain ⟨r,p,red⟩ := span_edges (f := f) s id q hq cut small
  let agrees (a b : Σ i, B i) (e : F a = F b) : Prop :=
    Move ((p a.1).step a.2 b.2 e) (p b.1)
  have star (a : Σ i, B i) : agrees a (q a) (hq a) := by
    by_cases ha : a ∈ s
    · exact red a ha
    have aux (b) (h : a = b) (e : F a = F b) : agrees a b e := by
      subst b
      exact .unit _ _
    exact aux _ (fix a ha) _
  have pair (a b : Σ i, B i) (e : F a = F b) : agrees a b e := by
    have ha := star a
    have hb : agrees b (q a) (e.symm.trans (hq a)) := by
      have aux (c) (g : q b = c) (h : F b = F c) : agrees b c h := by
        subst c
        exact star b
      exact aux _ (same a b e).symm _
    exact (Move.triangle (p a.1) a.2 (q a).2 b.2 (hq a) (e.symm.trans (hq a)).symm).symm.trans
      ((Move.step ha _ _ _).trans (Move.reverse hb))
  exact ⟨r,p,fun i j x y e ↦ pair ⟨i,x⟩ ⟨j,y⟩ e⟩

open private slide_image from ResolutionLoops

/-- At a point lying on several branches it suffices to connect the incident
indices, not to charge a separate stratum for every pair. Only the strata
containing that very point are allowed to cross the cut. -/
def SpansAtPoints {E : Type} (D : ι → Set Y) (l r : E → ι) (T : E → Set Y) : Prop :=
  ∀ z i j, z ∈ D i → z ∈ D j → ∀ u : Finset ι, i ∈ u → j ∉ u →
    ∃ e, z ∈ T e ∧ ((l e ∈ u ∧ r e ∉ u) ∨ (r e ∈ u ∧ l e ∉ u))

/-- Positive-dimensional gluings. Count connected strata, not their points.
No ordering of components and no global spanning tree is input. The sources
may resolve their images: fibres of each parametrization need only be connected. -/
theorem filled_of_few_strata (pieces : Pieces f) (cover : K = ⋃ i, range (f i))
    (conn : _root_.IsConnected K) (prop : ∀ i, IsProperMap (f i))
    (fib : ∀ i z, z ∈ range (f i) → _root_.IsConnected (f i ⁻¹' {z}))
    {E : Type} [Fintype E] (l r : E → ι) (T : E → Set Y)
    (ct : ∀ e, _root_.IsConnected (T e)) (sub : ∀ e, T e ⊆ range (f (l e)) ∩ range (f (r e)))
    (active : SpansAtPoints (fun i ↦ range (f i)) l r T)
    (small : Fintype.card E < Fintype.card ι) : Filled f := by
  classical
  have pick (e : E) : ∃ a : B (l e), ∃ b : B (r e), f (l e) a = f (r e) b ∧ f (l e) a ∈ T e := by
    obtain ⟨z,hz⟩ := (ct e).nonempty
    obtain ⟨⟨a,ha⟩,b,hb⟩ := sub e hz
    exact ⟨a,b,ha.trans hb.symm,ha.symm ▸ hz⟩
  choose a b eq mark using pick
  have cut (u : Finset ι) (hu : u.Nonempty) (nu : u ≠ Finset.univ) :
      ∃ e ∈ (Finset.univ : Finset E), (l e ∈ u ∧ r e ∉ u) ∨ (r e ∈ u ∧ l e ∉ u) := by
    obtain ⟨i,hi,j,hj,x,y,ex⟩ := cut_images pieces cover conn u hu nu
    obtain ⟨e,_,he⟩ := active _ i j (mem_range_self x) ⟨y,ex.symm⟩ u hi hj
    exact ⟨e,Finset.mem_univ _,he⟩
  obtain ⟨o,p,red⟩ := span_edges (f := f) Finset.univ (fun e ↦ ⟨l e,a e⟩)
    (fun e ↦ ⟨r e,b e⟩) eq cut (by rwa [Finset.card_univ])
  have edge (e : E) (x : B (l e)) (y : B (r e)) (ex : f (l e) x = f (r e) y)
      (hx : f (l e) x ∈ T e) : Move ((p (l e)).step x y ex) (p (r e)) := by
    exact (slide_image prop fib (p (l e)) (a' := eq e) (ct e).2 (sub e) hx (mark e)).trans
      (red e (Finset.mem_univ _))
  refine ⟨o,p,?_⟩
  intro i j x y hxy
  let U := Finset.univ.filter fun k ↦ ∃ w : B k, ∃ h : f i x = f k w,
    Move ((p i).step x w h) (p k)
  have start : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl,.unit _ _⟩
  have extend (k m : ι) (hk : k ∈ U) (hm : f i x ∈ range (f m))
      (step : ∀ (v : B k) (w : B m) (h : f k v = f m w), f i x = f k v →
        Move ((p k).step v w h) (p m)) : m ∈ U := by
    obtain ⟨v,hv,good⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨w,hw⟩ := hm
    have e := hv.symm.trans hw.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw.symm,
      (Move.triangle (p i) x v w hv e).symm.trans
        ((good.step v w e).trans (step v w e hv))⟩
  have stop : j ∈ U := by
    by_contra bad
    obtain ⟨e,he,cross⟩ := active _ i j (mem_range_self x) ⟨y,hxy.symm⟩ U start bad
    obtain ⟨hl,hr⟩ := sub e he
    rcases cross with ⟨hl',hr'⟩|⟨hr',hl'⟩
    · exact hr' (extend _ _ hl' hr fun v w h hv ↦ edge e v w h (hv ▸ he))
    exact hl' (extend _ _ hr' hl fun v w h hv ↦ Move.reverse
      (edge e w v h.symm ((hv.trans h) ▸ he)))
  obtain ⟨w,hw,good⟩ := (Finset.mem_filter.mp stop).2
  exact (slide_image prop fib (p i) (a' := hw) (isConnected_singleton (x := f i x)).2
    (singleton_subset_iff.mpr ⟨mem_range_self x,y,hxy.symm⟩) rfl rfl).trans good

end Counting
section Separation

/-- Two points on a single sheet of a split restriction cannot be joined
inside that restriction over the same base point unless they coincide. -/
private theorem joined_eq_of_split {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    {K : Set Y} (split : SplitsCovers K) {q : E → Y} (cov : IsCoveringMap q)
    (a b : ↥(q ⁻¹' K)) (path : Joined a b) (same : q a.val = q b.val) : a.val = b.val := by
  let k := K.restrictPreimage q
  have ck : Continuous k := (cov.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨A,initial,proj⟩ := split cov (k a) a.val rfl
  let γ := path.somePath
  have eq : (A ∘ k) ∘ γ = Subtype.val ∘ γ := by
    refine cov.eq_of_comp_eq ((A.continuous.comp ck).comp γ.continuous)
      (continuous_subtype_val.comp γ.continuous) (funext fun t ↦ proj (k (γ t))) 0 ?_
    simpa only [Function.comp_apply,γ.source] using initial
  have last := congrFun eq 1
  simp only [Function.comp_apply,γ.target] at last
  exact initial.symm.trans ((congrArg A (show k a = k b from Subtype.ext same)).trans last)

open KltGerm KltTransport KltFibre KltTopology KltLocalFixed
open private smooth_charts from SixFibreStep
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {x : π.An s₀}

/-- A statement about *every* finite étale map on the resolution. We fix
neither a prime nor a period detector and impose no codimension bound on `x`.
The two maps are jointly injective on the geometric points over `x`. -/
theorem detector_separation (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (hz : VanishingLoops (p.an hp.over ⁻¹' {x})) (e : A ⟶ P.Y) [IsFinite e] [Etale e]
    {a b : A.pt ℂ} (ha : (e ≫ p).pt a = x.val) (same : e.pt a = e.pt b) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    u.pt a = u.pt b → a = b := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  have : IsSFT (e ≫ P.π) := ⟨⟩
  let E : SchFT ℂ := ⟨A,e ≫ P.π⟩
  let g : E ⟶ (⟨P.Y,P.π⟩ : SchFT ℂ) := ⟨e,rfl⟩
  let S := p.an hp.over ⁻¹' {x}
  let := smooth_lpc P.π s₀
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp (connected_of_normal hp hd hn x)
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  have split : SplitsCovers S := (vanishing_iff_splits smooth_charts).mp hz
  have hb : (e ≫ p).pt b = x.val := by rw [Scheme.pt.pt_comp,← same,← Scheme.pt.pt_comp,ha]
  let point (z : A.pt ℂ) (h : (e ≫ p).pt z = x.val) : ↥(g.pt ⁻¹' S) :=
    ⟨⟨z,by change (e ≫ P.π).pt z = s₀
           rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,h]; exact x.property⟩,Subtype.ext h⟩
  intro u he
  have path := (joined_iff_same_branch hp hd e rfl x (point a ha) (point b hb)).mpr he
  exact congrArg Subtype.val (joined_eq_of_split split g.finCovering_pt.covering
    (point a ha) (point b hb) path (Subtype.ext same))

/-- A collision forces at least as many source identifications as there are
parametrizations. This applies even on a component of a nonsurjective detector
and to an arbitrary pair of points, not just an orbit of prime order. -/
theorem marks_least_of_collision (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] {a b : A.pt ℂ} (ha : (e ≫ p).pt a = x.val)
    (same : e.pt a = e.pt b) (ne : a ≠ b) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    u.pt a = u.pt b → ∀ {ι : Type} [Fintype ι] {B : ι → Type} [∀ j, TopologicalSpace (B j)]
      (f : ∀ j, B j → P.π.An s₀), Pieces f → (p.an hp.over ⁻¹' {x}) = ⋃ j, range (f j) →
      ∀ s : Finset (Σ j, B j), InjOn (fun z : Σ j, B j ↦ f z.1 z.2) (s : Set (Σ j, B j))ᶜ →
        Fintype.card ι ≤ s.card := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u eq ι _ B _ f pieces cover s inj
  by_contra! small
  have hc := connected_of_normal hp hd hn x
  have fill := filled_of_few_marks pieces cover hc s inj small
  have hz := vanishing_of_covered (.maps f pieces fill cover.subset) hc.nonempty
  exact ne (detector_separation hp hd hn hz e ha same eq)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s₀ → Set (Fil V)}

/-- Local descent needs vanishing only at this fibre; it does not require
finite period fibres or a global comparison on fundamental groups. -/
theorem lift_vanishing (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (hz : VanishingLoops (p.an hp.over ⁻¹' {x})) :
    HasLocalLift M period x := by
  obtain ⟨a,ha⟩ := hz
  apply (singleValued_iff_localLift hp hd hn h a).mp
  apply (singleValued_iff hp h x a).mpr
  rintro ⟨_,γ,rfl⟩
  exact Subtype.ext ((congrArg (h.covering.monodromyPerm a.val) (ha γ)).trans (map_one _))

/-- Direct descent on the base at this one point; no comparison or condition
on other fibres, and no finiteness assumption on the period fibres. -/
theorem lift_of_few_marks (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) {ι : Type} [Fintype ι]
    {B : ι → Type} [∀ j, TopologicalSpace (B j)] (f : ∀ j, B j → P.π.An s₀)
    (pieces : Pieces f) (cover : (p.an hp.over ⁻¹' {x}) = ⋃ j, range (f j))
    (s : Finset (Σ j, B j)) (inj : InjOn (fun z : Σ j, B j ↦ f z.1 z.2) (s : Set (Σ j, B j))ᶜ)
    (small : s.card < Fintype.card ι) : HasLocalLift M period x := by
  have hc := connected_of_normal hp hd hn x
  have fill := filled_of_few_marks pieces cover hc s inj small
  exact lift_vanishing hp hd hn h (vanishing_of_covered (.maps f pieces fill cover.subset) hc.nonempty)

open Positive.Active.CurvePeriod
open private line_smooth from SixFibreGerms
local notation "Line" => projectiveLine.ratPt

omit [LocallyOfFiniteType π] [IsOpenImmersion i] in
private theorem over_support (hp : P.Resolves i π p) (y : P.π.An s₀) :
    y ∈ p.an hp.over ⁻¹' {x} ↔ y.val.support ∈ p ⁻¹' {x.val.support} := by
  change p.an hp.over y = x ↔ p y.val.support = x.val.support
  rw [← Scheme.pt.support_pt]
  constructor
  · rintro rfl; rfl
  exact fun eq ↦ Subtype.ext (Scheme.pt.rational_ext π (p.an hp.over y).property x.property eq)

/-- The test on the scheme-theoretic resolution uses only the underlying
sets of the fibre and the maps from projective lines. In particular the
fibre need not be reduced, and the parametrizations need not be immersions.
We pull the exceptional set back along the injection of rational supports;
we never choose a complex point over an arbitrary scheme point. -/
theorem vanishing_of_marked_lines (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    {ι : Type} [Fintype ι] (g : ∀ _ : ι, projectiveLine.X ⟶ P.Y)
    (w : ∀ j, g j ≫ P.π = projectiveLine.π)
    (cover : p ⁻¹' {x.val.support} = ⋃ j, range (g j))
    (s : Finset (Σ _ : ι, ↥projectiveLine.X))
    (inj : InjOn (fun z : Σ _ : ι, ↥projectiveLine.X ↦ g z.1 z.2) (s : Set _)ᶜ)
    (small : s.card < Fintype.card ι) : VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  classical
  have := line_smooth
  have := IsQuasiProjective.isSeparated P.π
  let : LocallyPathConnectedSpace Line := smooth_lpc projectiveLine.π s₀
  let := FibreGerms.line_simplyConnected
  let f : ι → Line → P.π.An s₀ := fun j ↦ (g j).an (w j)
  have pieces : Pieces f := Pieces.of_compact fun j ↦ (g j).continuous_an (w j)
  have cov : (p.an hp.over ⁻¹' {x}) = ⋃ j, range (f j) := by
    ext y
    rw [over_support hp,cover,mem_iUnion,mem_iUnion]
    exact exists_congr fun j ↦ by
      have : LocallyOfFiniteType (g j ≫ P.π) := by rw [w j]; infer_instance
      have := locallyOfFiniteType_of_comp (g j) P.π
      exact ((g j).mem_range_an (w j) y).symm
  let d : (Σ _ : ι, Line) → (Σ _ : ι, ↥projectiveLine.X) :=
    Sigma.map id fun _ z ↦ z.val.support
  have mono : Function.Injective d := Function.injective_id.sigma_map fun _ a b eq ↦
    Subtype.ext (Scheme.pt.rational_ext projectiveLine.π a.property b.property eq)
  let t := s.preimage d mono.injOn
  have le : t.card ≤ s.card := Finset.card_le_card_of_injOn d
    (fun _ ha ↦ Finset.mem_preimage.mp ha) mono.injOn
  have inj' : InjOn (fun z : Σ _ : ι, Line ↦ f z.1 z.2) (t : Set _)ᶜ := by
    intro a ha b hb eq
    apply mono
    apply inj (fun h ↦ ha (Finset.mem_preimage.mpr h)) (fun h ↦ hb (Finset.mem_preimage.mpr h))
    change g a.1 a.2.val.support = g b.1 b.2.val.support
    rw [← Scheme.pt.support_pt,← Scheme.pt.support_pt]
    exact congrArg (fun y : P.π.An s₀ ↦ y.val.support) eq
  have hc := connected_of_normal hp hd hn x
  have fill := filled_of_few_marks pieces cov hc t inj' (le.trans_lt small)
  exact vanishing_of_covered (.maps f pieces fill cov.subset) hc.nonempty

/-- An entirely algebraic test allowing positive-dimensional intersections.
The `g` are closed smooth branches with dense affine cells (of possibly
varying dimensions). The strata and all the incidence checks live in the
Zariski topology on the resolution, including at nonclosed points. -/
theorem vanishing_of_cell_strata (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    {ι : Type} [Fintype ι] {W : ι → Scheme.{0}} (g : ∀ j, W j ⟶ P.Y)
    [∀ j, IsClosedImmersion (g j)] [∀ j, Smooth (g j ≫ P.π)]
    {n : ι → ℕ} (a : ∀ j, 𝔸(Fin (n j); Sp ℂ) ⟶ W j) [∀ j, IsOpenImmersion (a j)]
    (dense : ∀ j, DenseRange (a j)) (base : ∀ j, a j ≫ (g j ≫ P.π) = (𝔸(Fin (n j); Sp ℂ) ↘ Sp ℂ))
    (cover : p ⁻¹' {x.val.support} = ⋃ j, range (g j))
    {E : Type} [Fintype E] (l r : E → ι) (T : E → Set P.Y)
    (cl : ∀ e, IsClosed (T e)) (ct : ∀ e, _root_.IsConnected (T e))
    (sub : ∀ e, T e ⊆ range (g (l e)) ∩ range (g (r e)))
    (active : SpansAtPoints (fun j ↦ range (g j)) l r T)
    (small : Fintype.card E < Fintype.card ι) : VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  let f (j : ι) := (g j).an (s := s₀) (π' := P.π) rfl
  have sc (j : ι) : SimplyConnectedSpace ((g j ≫ P.π).An s₀) :=
    simple_of_affine_cell s₀ (a j) (dense j) (base j)
  let loc (j : ι) := smooth_lpc (g j ≫ P.π) s₀
  have emb (j : ι) : IsClosedEmbedding (f j) := (g j).isClosedEmbedding_an rfl
  have pieces : Pieces f := .of_closed (fun j ↦ (emb j).continuous) (fun j ↦ (emb j).isClosedMap)
  have fib (j : ι) (z : P.π.An s₀) (hz : z ∈ range (f j)) :
      _root_.IsConnected (f j ⁻¹' {z}) := by
    obtain ⟨y,rfl⟩ := hz
    have h : (f j ⁻¹' {f j y}).Subsingleton := fun _ hu _ hv ↦
      (emb j).injective (subsingleton_singleton hu hv)
    exact ⟨⟨y,rfl⟩,h.isPreconnected⟩
  have ran (j : ι) (z : P.π.An s₀) : z ∈ range (f j) ↔ z.val.support ∈ range (g j) :=
    (g j).mem_range_an rfl z
  have cov : (p.an hp.over ⁻¹' {x}) = ⋃ j, range (f j) := by
    ext y
    rw [over_support hp,cover,mem_iUnion,mem_iUnion]
    exact exists_congr fun j ↦ (ran j y).symm
  let S := fun e ↦ P.π.anSupport s₀ ⁻¹' T e
  have ct' (e : E) : _root_.IsConnected (S e) := connected_support _ _ _ (cl e) (ct e)
  have sub' (e : E) : S e ⊆ range (f (l e)) ∩ range (f (r e)) := by
    intro z hz
    exact ⟨(ran _ z).mpr (sub e hz).1,(ran _ z).mpr (sub e hz).2⟩
  have active' : SpansAtPoints (fun j ↦ range (f j)) l r S := by
    intro z i j hi hj
    exact active _ i j ((ran _ z).mp hi) ((ran _ z).mp hj)
  have hc := connected_of_normal hp hd hn x
  have fill := filled_of_few_strata pieces cov hc (fun j ↦ (emb j).isProperMap) fib
    l r S ct' sub' active' small
  exact vanishing_of_covered (.maps f pieces fill cov.subset) hc.nonempty

open KltFibrePrime KltPrime
open private card_one from SixKltFibrePrime
open private preserve from SixKltTransport

/-- With no geometric certificate assumed, fix any point `a` on the actual
fibre. One connected detector and one lift over `a` work for *all* prime
obstructions there. A prime obstruction forces a whole irreducible centre
through the given point, of codimension bounded by the embedding dimension
at that one normalization branch. On every complex specialization the same
prime still divides the germ image and some fibre loop survives upstairs. -/
theorem prime_loop_centres (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (a : ↥(p.an hp.over ⁻¹' {x})) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e) (z : (e ≫ p).An x.val),
      Etale e ∧ ConnectedSpace A.X ∧ e.pt z.val = a.val.val ∧
      ∀ l : ℕ, l.Prime → l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) →
        let g := e ≫ p
        let t := g.toNormalization.pt z.val
        ∃ q : X, q ⤳ x.val.support ∧ 1 < Order.coheight q ∧
          Order.coheight q ≤ fibreEDim (g.fromNormalization.mapOs t.support) ∧
          ∀ y : π.An s₀, q ⤳ y.val.support →
            ¬ VanishingLoops (p.an hp.over ⁻¹' {y}) ∧ ¬ HasLocalLift M period y ∧
            ∀ b : ↥(p.an hp.over ⁻¹' {y}), l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,he,ca,_,reach,test⟩ := prime_actions hp hd hn h a.val
  obtain ⟨v⟩ := (reach a.val).mpr (Joined.refl _)
  let z : (e ≫ p).An x.val := ⟨v.val,by
    rw [Scheme.pt.pt_comp,v.property]
    exact congrArg Subtype.val (show p.an hp.over a.val = x from a.property)⟩
  refine ⟨A,e,hf,z,he,ca,v.property,?_⟩
  intro l pl div g t
  let u := g.toNormalization
  let branch : g.fromNormalization.An x.val := ⟨t,by
    change g.fromNormalization.pt (u.pt z.val) = x.val
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact z.property⟩
  obtain ⟨d,de,ord,free,same⟩ := (test x a branch l pl).mp div
  have ne : d ≠ 1 := fun eq ↦ pl.ne_one (ord.symm.trans (by rw [eq,orderOf_one]))
  obtain ⟨Z,_,cod,hit,bound⟩ := collision_centres hp hn e d de ne
  have hz : (g ≫ π).pt z.val = s₀ := by rw [Scheme.pt.pt_comp,z.property]; exact x.property
  obtain ⟨q,spec,sub,dim⟩ := bound z.val hz (same z.val rfl)
  rw [z.property] at spec
  refine ⟨q,spec,cod q (sub (subset_closure (mem_singleton q))),dim,?_⟩
  intro y hy
  obtain ⟨w,gw,eq⟩ := (hit y.val).mp (sub hy.mem_closure)
  let s : g.fromNormalization.An y.val := ⟨u.pt w,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact gw⟩
  have persistent (b : ↥(p.an hp.over ⁻¹' {y})) :
      l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b) :=
    (test y b s l pl).mpr ⟨d,de,ord,free,
      preserve g d (by unfold g; rw [← Category.assoc,de]) w s.val rfl eq⟩
  have bad : ¬ HasLocalLift M period y := by
    intro good
    obtain ⟨b,hb⟩ := (connected_of_normal hp hd hn y).nonempty
    have dv := persistent ⟨b,hb⟩
    rw [(card_one hp hd hn h y _).mpr good] at dv
    exact pl.not_dvd_one dv
  exact ⟨fun hz ↦ bad (lift_vanishing hp hd hn h hz),bad,persistent⟩

/-- A nonclosed centre cannot have only finitely many complex specializations
in an open that contains its generic point. No separatedness of X is used. -/
private theorem infinite_specializations (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    {q : X} (nq : ¬ IsClosed {q}) (U : X.Opens) (hq : q ∈ U) :
    {y : π.An s₀ | y.val.support ∈ U ∧ q ⤳ y.val.support}.Infinite := by
  let F := {y : π.An s₀ | y.val.support ∈ U ∧ q ⤳ y.val.support}
  intro fin
  have := LocallyOfFiniteType.jacobsonSpace π
  have closed (y : π.An s₀) : IsClosed {y.val.support} := by
    have eq : y.val.hom ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom y.property).trans Sp.map_id
    have : LocallyOfFiniteType (y.val.hom ≫ π) := by rw [eq]; infer_instance
    have := locallyOfFiniteType_of_comp y.val.hom π
    exact y.val.hom.closePoints_subset_preimage_closedPoints
      (show IsLocalRing.closedPoint ℂ ∈ closedPoints ↥(Sp ℂ) from isClosed_singleton)
  let D := ⋃ y ∈ F, ({y.val.support} : Set X)
  have cl : IsClosed D := fin.isClosed_biUnion fun y _ ↦ closed y
  have away : q ∉ D := by
    intro m
    obtain ⟨y,_,hy⟩ := mem_iUnion₂.mp m
    exact nq ((show q = y.val.support from hy).symm ▸ closed y)
  obtain ⟨t,⟨spec,hu,hd⟩,ht⟩ := nonempty_inter_closedPoints
    (show (closure {q} ∩ ((U : Set X) ∩ Dᶜ)).Nonempty from
      ⟨q,subset_closure (mem_singleton q),hq,away⟩)
    (isClosed_closure.isLocallyClosed.inter (U.isOpen.inter cl.isOpen_compl).isLocallyClosed)
  let y : π.An s₀ := ⟨⟨pointOfClosedPoint π t ht⟩,Scheme.pt.ext
    ((pointOfClosedPoint_comp π t ht).trans Sp.map_id.symm)⟩
  have ey : y.val.support = t := pointOfClosedPoint_apply ..
  have my : y ∈ F := by
    change y.val.support ∈ U ∧ q ⤳ y.val.support
    rw [ey]
    exact ⟨hu,specializes_iff_mem_closure.mpr spec⟩
  exact hd (mem_iUnion₂.mpr ⟨y,my,ey.symm⟩)

/-- High-codimension alternative without any isolation or dimension
hypothesis. Either the branch embedding dimension is at least the full
codimension of `x`, or every Zariski neighbourhood contains infinitely many
bad fibres with surviving loops, all detected by the very same prime. -/
theorem bad_point_alternative (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (bad : ¬ HasLocalLift M period x) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e) (z : (e ≫ p).An x.val),
      Etale e ∧ ConnectedSpace A.X ∧
      let g := e ≫ p
      let t := g.toNormalization.pt z.val
      Order.coheight x.val.support ≤ fibreEDim (g.fromNormalization.mapOs t.support) ∨
        ∃ l : ℕ, l.Prime ∧ ∀ U : X.Opens, x.val.support ∈ U →
          {y : π.An s₀ | y.val.support ∈ U ∧ ¬ VanishingLoops (p.an hp.over ⁻¹' {y}) ∧
            ¬ HasLocalLift M period y ∧ ∀ b : ↥(p.an hp.over ⁻¹' {y}),
              l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)}.Infinite := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨v,hv⟩ := (connected_of_normal hp hd hn x).nonempty
  let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨v,hv⟩
  obtain ⟨A,e,hf,z,he,ca,_,centre⟩ := prime_loop_centres hp hd hn h a
  obtain ⟨l,pl,div⟩ := Nat.exists_prime_and_dvd (mt (card_one hp hd hn h x a).mp bad)
  obtain ⟨q,spec,_,dim,all⟩ := centre l pl div
  refine ⟨A,e,hf,z,he,ca,?_⟩
  by_cases cl : IsClosed {q}
  · have eq : x.val.support = q := spec.mem_closed cl (mem_singleton _)
    exact Or.inl (by rw [eq]; exact dim)
  refine Or.inr ⟨l,pl,?_⟩
  intro U hx
  exact (infinite_specializations π cl U (spec.mem_open U.isOpen hx)).mono
    (fun y hy ↦ ⟨hy.1,all y hy.2⟩)

end Separation
end Positive.TheoremSix.KltDescent
end
