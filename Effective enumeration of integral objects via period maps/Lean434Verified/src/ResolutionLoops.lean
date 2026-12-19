import ResolutionPeriod

/-!
# A local dual-complex test for the loop step in §6

Use closed maps `f i : X i → Y` covering the fibre. In particular these can be
inclusions of closed branches, or proper parametrizations of singular branches.
An edge remembers a pair of points with equal images. It can slide inside one
connected part of the double locus. A triangle uses three points with the same
image. Thus different components of a double locus (including self-intersections)
are not silently identified.

We transport path classes along words of edges, prove invariance under elementary
moves, and descend through the closed maps. There is no comparison of the two
ambient fundamental groups and no neighbourhood retraction in the hypotheses.

In `CellCover` the entire test takes place on the scheme fibre. We prove that
smooth branches with a dense affine-space cell are simply connected and that
the Zariski incidence certificate transfers to their complex points.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section
namespace Q478.Res.Glue
namespace FibreNerve

universe u v w
variable {ι : Type u} {X : ι → Type v} {Y : Type w}

/-- An edge path in the dual complex, marked by actual points of the overlaps. -/
inductive Walk (f : ∀ i, X i → Y) (r : ι) : ι → Type (max u v) where
  | nil : Walk f r r
  | step {i j : ι} (p : Walk f r i) (x : X i) (y : X j) (h : f i x = f j y) : Walk f r j

variable [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → Y} {r i j k : ι}

/-- Edge-path relations, allowing a change of marked point on one connected
stratum. The triangle with identical first and last point cancels a backtrack. -/
inductive Move {f : ∀ i, X i → Y} {r : ι} : ∀ {i : ι}, Walk f r i → Walk f r i → Prop where
  | refl {i : ι} (p : Walk f r i) : Move p p
  | symm {i : ι} {p q : Walk f r i} (h : Move p q) : Move q p
  | trans {i : ι} {p q t : Walk f r i} (h : Move p q) (g : Move q t) : Move p t
  | step {i j : ι} {p q : Walk f r i} (h : Move p q) (x : X i) (y : X j) (e : f i x = f j y) :
      Move (p.step x y e) (q.step x y e)
  | unit {i : ι} (p : Walk f r i) (x : X i) : Move (p.step x x rfl) p
  | triangle {i j k : ι} (p : Walk f r i) (x : X i) (y : X j) (z : X k)
      (a : f i x = f j y) (b : f j y = f k z) :
      Move ((p.step x y a).step y z b) (p.step x z (a.trans b))
  | slide {i j : ι} (p : Walk f r i) {x x' : X i} {y y' : X j}
      {a : f i x = f j y} {b : f i x' = f j y'} {S : Set (X i × X j)}
      (hc : IsPreconnected S) (he : ∀ t ∈ S, f i t.1 = f j t.2)
      (hs : (x, y) ∈ S) (ht : (x', y') ∈ S) : Move (p.step x y a) (p.step x' y' b)

/-- Pick one word to each vertex. Each extra edge must reduce to the chosen
word by a finite derivation in the dual two-skeleton. -/
def Filled (f : ∀ i, X i → Y) : Prop :=
  ∃ r : ι, ∃ p : ∀ i, Walk f r i, ∀ i j (x : X i) (y : X j) (e : f i x = f j y),
    Move ((p i).step x y e) (p j)

variable [TopologicalSpace Y]

/-- Hypotheses on the sources and maps of the individual branches. -/
structure Pieces (f : ∀ i, X i → Y) : Prop where
  assembly : ∀ i, FibreAssembly (univ : Set (X i))
  cont : ∀ i, Continuous (f i)
  closed : ∀ i, IsClosedMap (f i)

/-- The individual sources may be noncompact. -/
theorem Pieces.of_closed [∀ i, SimplyConnectedSpace (X i)]
    [∀ i, LocallyPathConnectedSpace (X i)] (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, IsClosedMap (f i)) : Pieces f := by
  refine ⟨fun i ↦ .piece isClosed_univ ?_ ?_, hf, hc⟩
  · exact (Homeomorph.Set.univ (X i)).toHomotopyEquiv.simplyConnectedSpace
  · exact (Homeomorph.Set.univ (X i)).symm.locallyPathConnectedSpace

/-- In particular the pieces may be arbitrary simply connected, locally path
connected compact spaces mapping to a Hausdorff resolution. -/
theorem Pieces.of_compact [T2Space Y] [∀ i, CompactSpace (X i)]
    [∀ i, SimplyConnectedSpace (X i)] [∀ i, LocallyPathConnectedSpace (X i)]
    (hf : ∀ i, Continuous (f i)) : Pieces f :=
  .of_closed hf fun i ↦ (hf i).isClosedMap

private structure Label (f : ∀ i, X i → Y) (o : Y) (i : ι) where
  val : X i → Endpoint.Class o
  cont : Continuous val
  dest : ∀ z, (val z).dest = f i z

variable (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (b : Pieces f) {o : Y}

include sc b in
private theorem start (x : X i) (a : Endpoint.Class o) (ha : a.dest = f i x) :
    ∃ s : Label f o i, s.val x = a := by
  obtain ⟨s, hs, he, hx⟩ := (b.assembly i).lift_classes sc (b.cont i).continuousOn
    x (mem_univ _) a ha
  exact ⟨⟨s, continuousOn_univ.mp hs, fun z ↦ he z (mem_univ _)⟩, hx⟩

include sc b in
private theorem unique (s t : Label f o i) (x : X i) (h : s.val x = t.val x) : s = t := by
  have he : EqOn s.val t.val univ :=
    (Endpoint.separated sc).eqOn_of_comp_eqOn (Endpoint.local_inj sc)
      (b.assembly i).connected.isPreconnected s.cont.continuousOn t.cont.continuousOn
      (fun z _ ↦ (s.dest z).trans (t.dest z).symm) (mem_univ x) h
  have eq := funext fun z ↦ he (mem_univ z)
  cases s
  cases t
  congr 1

private def transport (s : Label f o i) (x : X i) (y : X j) (e : f i x = f j y) :
    Label f o j := (start sc b y (s.val x) ((s.dest x).trans e)).choose

private theorem transport_at (s : Label f o i) (x : X i) (y : X j) (e : f i x = f j y) :
    (transport sc b s x y e).val y = s.val x :=
  (start sc b y (s.val x) ((s.dest x).trans e)).choose_spec

private def along (s : Label f o r) : {i : ι} → Walk f r i → Label f o i
  | _, .nil => s
  | _, .step p x y e => transport sc b (along s p) x y e

private theorem invariant (s : Label f o r) {p q : Walk f r i} (h : Move p q) :
    along sc b s p = along sc b s q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | step _ x y e ih => simp only [along, ih]
  | unit p x => exact unique sc b _ _ x (transport_at sc b (along sc b s p) x x rfl)
  | triangle p x y z a c =>
    apply unique sc b _ _ z
    simp only [along, transport_at]
  | @slide i j p x x' y y' a c S hc he hs ht =>
    let u := along sc b s p
    let v := transport sc b u x y a
    have eq : EqOn (u.val ∘ Prod.fst) (v.val ∘ Prod.snd) S :=
      (Endpoint.separated sc).eqOn_of_comp_eqOn (Endpoint.local_inj sc) hc
        (u.cont.comp continuous_fst).continuousOn (v.cont.comp continuous_snd).continuousOn
        (fun t h ↦ (u.dest t.1).trans ((he t h).trans (v.dest t.2).symm)) hs
        (transport_at sc b u x y a).symm
    exact unique sc b _ _ y' ((eq ht).symm.trans (transport_at sc b u x' y' c).symm)

include sc b in
/-- Descend through all parametrizations at once. Even a noninjective
parametrization is allowed, since `Filled` also tests its self-edges. -/
theorem Filled.lift [Finite ι] (h : Filled f) :
    ∃ o : Y, ∃ s : Y → Endpoint.Class o, ContinuousOn s (⋃ i, range (f i)) ∧
      ∀ z ∈ ⋃ i, range (f i), (s z).dest = z := by
  obtain ⟨r, p, reduce⟩ := h
  obtain ⟨x, _⟩ := (b.assembly r).connected.nonempty
  let o := f r x
  obtain ⟨a, _⟩ := start sc b x (⟨o, .refl _⟩ : Endpoint.Class o) rfl
  let t (i : ι) := along sc b a (p i)
  let F : (Σ i, X i) → Y := fun z ↦ f z.1 z.2
  let g : (Σ i, X i) → Endpoint.Class o := fun z ↦ (t z.1).val z.2
  have agree : g.FactorsThrough F := by
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    have h := invariant sc b a (reduce i j u v e)
    exact (transport_at sc b (t i) u v e).symm.trans (congrArg (fun l ↦ l.val v) h)
  let s := Function.extend F g (fun _ ↦ a.val x)
  have eq (i : ι) (z : X i) : s (f i z) = (t i).val z := agree.extend_apply _ ⟨i, z⟩
  refine ⟨o, s, (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i ↦ (b.closed i).isClosed_range) (fun i ↦ ?_), ?_⟩
  · have q : IsQuotientMap (rangeFactorization (f i)) :=
      ((b.closed i).codRestrict (fun z ↦ mem_range_self z)).isQuotientMap
        (b.cont i).rangeFactorization rangeFactorization_surjective
    exact continuousOn_iff_continuous_domRestrict.mpr
      (q.continuous_iff.mpr ((t i).cont.congr fun z ↦ (eq i z).symm))
  · intro z hz
    obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hz
    rw [eq, (t i).dest]

include sc b in
/-- All basepoints work, without a path connectivity assumption on the subset.
The pieces may extend outside the fibre. -/
theorem Filled.map_eq_one [Finite ι] (h : Filled f) {K : Set Y}
    (cover : K ⊆ ⋃ i, range (f i)) (x : K) (γ : FundamentalGroup K x) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K, Y)) x γ = 1 := by
  obtain ⟨o, s, hs, he⟩ := h.lift sc b
  exact Endpoint.map_eq_one sc _ (fun z : K ↦ s z.val)
    (continuousOn_iff_continuous_domRestrict.mp (hs.mono cover))
    (fun z ↦ he z.val (cover z.property)) x γ

include sc b in
/-- The input needed for `normal_period_at` on a nonempty fibre. -/
theorem Filled.vanishing [Finite ι] (h : Filled f) {K : Set Y} (hne : K.Nonempty)
    (cover : K ⊆ ⋃ i, range (f i)) : VanishingLoops K := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩, h.map_eq_one sc b cover _⟩

/-! ## A criterion using only the images of the branches

For proper parametrizations with connected fibres, slides can be checked
downstairs. The inverse image of a connected diagonal stratum in the product
is connected. This also applies to closed embeddings without compactness.
-/

variable {B : ι → Set Y}

/-- A spanning tree with one marked point on each attaching edge. The mark
at the root is only a witness of nonemptiness. -/
structure Tree (B : ι → Set Y) where
  root : ι
  parent : ι → ι
  depth : ι → ℕ
  down : ∀ i, i ≠ root → depth (parent i) < depth i
  mark : ι → Y
  here : ∀ i, mark i ∈ B i
  there : ∀ i, i ≠ root → mark i ∈ B (parent i)

/-- Grow the set of verified edges from the tree by traversing a connected
part of a double locus or using a triangle at an actual triple point. -/
inductive Tree.Edge (T : Tree B) : ι → ι → Y → Prop where
  | self (i : ι) (z : Y) (hz : z ∈ B i) : T.Edge i i z
  | tree (i : ι) (hi : i ≠ T.root) : T.Edge (T.parent i) i (T.mark i)
  | symm {i j : ι} {z : Y} (h : T.Edge i j z) : T.Edge j i z
  | triangle {i j k : ι} {z : Y} (h : T.Edge i j z) (g : T.Edge j k z) : T.Edge i k z
  | across {i j : ι} {x z : Y} {S : Set Y} (h : T.Edge i j x)
      (hc : IsPreconnected S) (sub : S ⊆ B i ∩ B j) (hx : x ∈ S) (hz : z ∈ S) : T.Edge i j z

/-- Sufficient incidence test. When the double loci have finitely many
components, one representative per component suffices. -/
def Triangulated (B : ι → Set Y) : Prop :=
  ∃ T : Tree B, ∀ i j z, z ∈ B i ∩ B j → T.Edge i j z

theorem Tree.Edge.mem {T : Tree B} {z : Y} (h : T.Edge i j z) : z ∈ B i ∩ B j := by
  induction h with
  | self _ _ h => exact ⟨h, h⟩
  | tree i hi => exact ⟨T.there i hi, T.here i⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | triangle _ _ ih ig => exact ⟨ih.1, ig.2⟩
  | across _ _ sub _ hz _ => exact sub hz

omit [TopologicalSpace Y] in
private theorem Move.reverse {p : Walk f r i} {q : Walk f r j}
    {x : X i} {y : X j} {e : f i x = f j y} (h : Move (p.step x y e) q) :
    Move (q.step y x e.symm) p :=
  (h.symm.step y x e.symm).trans ((Move.triangle p x y x e e.symm).trans (.unit p x))

variable (proper : ∀ i, IsProperMap (f i))
    (fib : ∀ i z, z ∈ range (f i) → IsConnected (f i ⁻¹' {z}))

include proper fib in
private theorem slide_image (p : Walk f r i) {x x' : X i} {y y' : X j}
    {a : f i x = f j y} {a' : f i x' = f j y'} {S : Set Y} (hc : IsPreconnected S)
    (sub : S ⊆ range (f i) ∩ range (f j)) (hx : f i x ∈ S) (hx' : f i x' ∈ S) :
    Move (p.step x y a) (p.step x' y' a') := by
  let F := Prod.map (f i) (f j)
  let D := (fun z : Y ↦ (z, z)) '' S
  have hD : IsConnected D := (show IsConnected S from ⟨⟨_, hx⟩, hc⟩).image _
    (continuous_id.prodMk continuous_id).continuousOn
  have h : IsConnected (F ⁻¹' D) := by
    apply connected_resolution_preimage _ _ ((proper i).prodMap (proper j)).isClosedMap hD
    rintro _ ⟨z, hz, rfl⟩
    have e : F ⁻¹' {(z, z)} = (f i ⁻¹' {z}) ×ˢ (f j ⁻¹' {z}) := by
      ext ⟨u, v⟩
      simp [F, Prod.mk.injEq]
    rw [e]
    exact (fib i z (sub hz).1).prod (fib j z (sub hz).2)
  refine .slide p h.isPreconnected ?_ ⟨_, hx, Prod.ext rfl a⟩ ⟨_, hx', Prod.ext rfl a'⟩
  rintro t ⟨z, _, e⟩
  exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)

variable (T : Tree (fun i ↦ range (f i)))

open scoped Classical in
private def route (i : ι) : Walk f T.root i :=
  if h : i = T.root then h.symm ▸ Walk.nil
  else (route (T.parent i)).step (T.there i h).choose (T.here i).choose
    ((T.there i h).choose_spec.trans (T.here i).choose_spec.symm)
termination_by T.depth i
decreasing_by exact T.down i h

include proper fib in
private theorem reduce_edge {z : Y} (h : T.Edge i j z) :
    ∀ (x : X i) (y : X j) (a : f i x = z) (c : f j y = z),
      Move ((route T i).step x y (a.trans c.symm)) (route T j) := by
  induction h with
  | self i z hz =>
    intro x y a c
    exact (slide_image proper fib (route T i) isPreconnected_singleton
      (singleton_subset_iff.mpr ⟨hz, hz⟩) a a).trans (.unit _ x)
  | tree i hi =>
    intro x y a c
    conv_rhs => rw [route, dite_eq_right hi]
    exact slide_image proper fib _ isPreconnected_singleton
      (singleton_subset_iff.mpr ⟨T.there i hi, T.here i⟩) a (T.there i hi).choose_spec
  | symm _ ih =>
    intro x y a c
    exact (ih y x c a).reverse
  | @triangle i j k z h _ ih ig =>
    intro x w a c
    obtain ⟨y, d⟩ := h.mem.2
    exact (Move.triangle (route T i) x y w (a.trans d.symm) (d.trans c.symm)).symm.trans
      (((ih x y a d).step y w (d.trans c.symm)).trans (ig y w d c))
  | @across i j z w S h hc sub hz hw ih =>
    intro u v a c
    obtain ⟨x, ex⟩ := h.mem.1
    obtain ⟨y, ey⟩ := h.mem.2
    exact (slide_image proper fib _ hc sub (a.symm ▸ hw) (ex.symm ▸ hz)).trans (ih x y ex ey)

include proper fib in
/-- The image-level incidence test handles proper parametrizations with
connected fibres, including singular images. -/
theorem Triangulated.filled (h : Triangulated fun i ↦ range (f i)) : Filled f := by
  obtain ⟨T, ht⟩ := h
  refine ⟨T.root, route T, fun i j x y e ↦ ?_⟩
  exact reduce_edge proper fib T (ht i j (f i x) ⟨mem_range_self x, y, e.symm⟩) x y rfl e.symm

/-! ## Tests involving just intersections, with no edge words as input -/

/-- Tree case, e.g. a tree of smooth rational curves. It suffices to give a
root, decreasing parent links with connected intersections and no other edges.
Neither marks nor a contraction of the branches have to be supplied. -/
theorem Triangulated.of_tree (r : ι) (parent : ι → ι) (depth : ι → ℕ)
    (root : (B r).Nonempty) (down : ∀ i, i ≠ r → depth (parent i) < depth i)
    (attach : ∀ i, i ≠ r → IsConnected (B i ∩ B (parent i)))
    (edges : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty →
      (i ≠ r ∧ parent i = j) ∨ (j ≠ r ∧ parent j = i)) : Triangulated B := by
  have marks (i : ι) : ∃ z ∈ B i, i ≠ r → z ∈ B (parent i) := by
    by_cases hi : i = r
    · subst i
      exact ⟨root.choose, root.choose_spec, fun h ↦ (h rfl).elim⟩
    obtain ⟨z, hz, hp⟩ := (attach i hi).nonempty
    exact ⟨z, hz, fun _ ↦ hp⟩
  choose a ha hb using marks
  let T : Tree B := ⟨r, parent, depth, down, a, ha, hb⟩
  have along (i : ι) (hi : i ≠ r) (z : Y) (hz : z ∈ B i ∩ B (parent i)) :
      T.Edge i (parent i) z :=
    .across (Tree.Edge.tree (T := T) i hi).symm (attach i hi).isPreconnected
      (Subset.refl _) ⟨ha i, hb i hi⟩ hz
  refine ⟨T, fun i j z hz ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    exact .self i z hz.1
  rcases edges i j hij ⟨z, hz⟩ with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
  · exact along i hi z hz
  · exact (along j hj z ⟨hz.2, hz.1⟩).symm

/-- Give a rank to each double stratum. In every component there must be a
marked tree edge, or a triple point where both other edges have smaller rank.
The rank need not be symmetric or constant on a component. -/
theorem Triangulated.of_rank (T : Tree B) (rank : ι → ι → Y → ℕ)
    (test : ∀ i j z, z ∈ B i ∩ B j → i ≠ j →
      ∃ w ∈ connectedComponentIn (B i ∩ B j) z,
        (j ≠ T.root ∧ i = T.parent j ∧ w = T.mark j) ∨
        (i ≠ T.root ∧ j = T.parent i ∧ w = T.mark i) ∨
        ∃ k, w ∈ B k ∧ rank i k w < rank i j z ∧ rank k j w < rank i j z) :
    Triangulated B := by
  refine ⟨T, ?_⟩
  suffices h : ∀ n i j z, rank i j z = n → z ∈ B i ∩ B j → T.Edge i j z from
    fun i j z ↦ h _ i j z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j z hn hz
    by_cases hij : i = j
    · subst j
      exact .self _ _ hz.1
    obtain ⟨w, hw, t⟩ := test i j z hz hij
    have hs := connectedComponentIn_subset (B i ∩ B j) z
    refine .across ?_ isPreconnected_connectedComponentIn hs hw (mem_connectedComponentIn hz)
    rcases t with ⟨hj, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩ | ⟨k, hk, hl, hr⟩
    · exact .tree j hj
    · exact (Tree.Edge.tree (T := T) i hi).symm
    · exact .triangle (ih _ (hl.trans_eq hn) i k w rfl ⟨(hs hw).1, hk⟩)
        (ih _ (hr.trans_eq hn) k j w rfl ⟨hk, (hs hw).2⟩)

/-- Cone test. The spokes are connected, but the other pairwise intersections
may be disconnected. Each of their components must reach the central branch. -/
theorem Triangulated.of_cone (r : ι) (spoke : ∀ i, IsConnected (B i ∩ B r))
    (meet : ∀ i j, i ≠ r → j ≠ r → i ≠ j → ∀ z ∈ B i ∩ B j,
      (connectedComponentIn (B i ∩ B j) z ∩ B r).Nonempty) : Triangulated B := by
  classical
  choose a ha using fun i ↦ (spoke i).nonempty
  let T : Tree B := {
    root := r
    parent := fun _ ↦ r
    depth := fun i ↦ if i = r then 0 else 1
    down := fun i hi ↦ by simp [hi]
    mark := a
    here := fun i ↦ (ha i).1
    there := fun i _ ↦ (ha i).2 }
  have radial (i : ι) (z : Y) (hz : z ∈ B i ∩ B r) : T.Edge i r z := by
    by_cases hi : i = r
    · subst i
      exact .self _ _ hz.1
    exact .across (Tree.Edge.tree (T := T) i hi).symm (spoke i).isPreconnected
      (Subset.refl _) (ha i) hz
  refine ⟨T, fun i j z hz ↦ ?_⟩
  by_cases hi : i = r
  · subst i
    exact (radial j z ⟨hz.2, hz.1⟩).symm
  by_cases hj : j = r
  · subst j
    exact radial i z hz
  by_cases hij : i = j
  · subst j
    exact .self _ _ hz.1
  obtain ⟨w, hw, hr⟩ := meet i j hi hj hij z hz
  have hs := connectedComponentIn_subset (B i ∩ B j) z
  exact .across (.triangle (radial i w ⟨(hs hw).1, hr⟩) (radial j w ⟨(hs hw).2, hr⟩).symm)
    isPreconnected_connectedComponentIn hs hw (mem_connectedComponentIn hz)

/-- Pull back the certificate along a map preserving connectedness of closed
strata under inverse images. The map need not hit a given mark. Any point
over its closure will do, even when the original mark is a generic point. -/
theorem Triangulated.preimage {Z : Type*} [TopologicalSpace Z] (q : Z → Y)
    (conn : ∀ C : Set Y, IsClosed C → IsConnected C → IsConnected (q ⁻¹' C))
    (closed : ∀ i, IsClosed (B i)) (h : Triangulated B) :
    Triangulated fun i ↦ q ⁻¹' B i := by
  obtain ⟨T, gen⟩ := h
  have point (x : Y) := conn (closure {x}) isClosed_closure isConnected_singleton.closure
  choose a ha using fun x ↦ (point x).nonempty
  have mem {x : Y} {i : ι} (hx : x ∈ B i) : closure {x} ⊆ B i :=
    closure_minimal (singleton_subset_iff.mpr hx) (closed i)
  let R : Tree (fun i ↦ q ⁻¹' B i) := {
    root := T.root
    parent := T.parent
    depth := T.depth
    down := T.down
    mark := a ∘ T.mark
    here := fun i ↦ mem (T.here i) (ha _)
    there := fun i hi ↦ mem (T.there i hi) (ha _) }
  have transfer {i j : ι} {x : Y} (e : T.Edge i j x) :
      ∀ z : Z, q z ∈ closure {x} → R.Edge i j z := by
    induction e with
    | self i x hx => exact fun z hz ↦ .self i z (mem hx hz)
    | tree i hi =>
      intro z hz
      exact .across (.tree i hi) (point (T.mark i)).isPreconnected
        (fun _ h ↦ ⟨mem (T.there i hi) h, mem (T.here i) h⟩) (ha _) hz
    | symm _ ih => exact fun z hz ↦ (ih z hz).symm
    | triangle _ _ ih ig => exact fun z hz ↦ .triangle (ih z hz) (ig z hz)
    | @across i j x y C _ hc sub hx hy ih =>
      intro z hz
      have cs := conn (closure C) isClosed_closure (IsConnected.closure ⟨⟨x, hx⟩, hc⟩)
      have inc := closure_minimal sub ((closed i).inter (closed j))
      exact .across (ih (a x) (ha x)) cs.isPreconnected (fun _ h ↦ inc h)
        (closure_mono (singleton_subset_iff.mpr hx) (ha x))
        (closure_mono (singleton_subset_iff.mpr hy) hz)
  exact ⟨R, fun i j z hz ↦ transfer (gen i j (q z) hz) z (subset_closure (mem_singleton _))⟩

/-- All data are local to a set in the resolution. The covering branches may
extend beyond it. No fundamental groups, path lifts or endpoint classes occur
in this predicate. -/
inductive Covered (K : Set Y) : Prop where
  | maps {ι : Type} [Finite ι] {X : ι → Type w} [∀ i, TopologicalSpace (X i)]
      (f : ∀ i, X i → Y) (pieces : Pieces f) (fill : Filled f)
      (cover : K ⊆ ⋃ i, range (f i)) : Covered K

variable {K : Set Y}

section Image

variable {Z : Type w} (g : Y → Z)

private def Walk.map : {i : ι} → Walk f r i → Walk (fun i ↦ g ∘ f i) r i
  | _, .nil => .nil
  | _, .step p x y e => (map p).step x y (congrArg g e)

omit [TopologicalSpace Y] in
private theorem Move.map {p q : Walk f r i} (h : Move p q) : Move (p.map g) (q.map g) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | step _ x y e ih => exact ih.step x y (congrArg g e)
  | unit p x => exact .unit (p.map g) x
  | triangle p x y z a c => exact .triangle (p.map g) x y z (congrArg g a) (congrArg g c)
  | slide p hc he hs ht => exact .slide (p.map g) hc (fun t h ↦ congrArg g (he t h)) hs ht

/-- A closed embedding of the entire fibre preserves the same certificate,
even if the branches only exist after base change to the geometric point. -/
theorem Covered.image [TopologicalSpace Z] (hg : IsClosedEmbedding g) (h : Covered K) :
    Covered (g '' K) := by
  obtain ⟨f, b, ⟨r, p, reduce⟩, cover⟩ := h
  refine .maps (fun i ↦ g ∘ f i) ⟨b.assembly, fun i ↦ hg.continuous.comp (b.cont i),
    fun i ↦ hg.isClosedMap.comp (b.closed i)⟩ ⟨r, fun i ↦ (p i).map g, ?_⟩ ?_
  · intro i j x y e
    exact (reduce i j x y (hg.injective e)).map g
  · simpa only [image_iUnion, range_comp] using image_mono (f := g) cover

end Image

/-- Closed embeddings have singleton nonempty fibres, so only their images
enter the dual-complex test. -/
theorem Covered.of_embeddings {ι : Type} [Finite ι] {X : ι → Type w}
    [∀ i, TopologicalSpace (X i)] [∀ i, SimplyConnectedSpace (X i)]
    [∀ i, LocallyPathConnectedSpace (X i)] {f : ∀ i, X i → Y}
    (emb : ∀ i, IsClosedEmbedding (f i)) (h : Triangulated fun i ↦ range (f i))
    (cover : K ⊆ ⋃ i, range (f i)) : Covered K := by
  have fib (i : ι) (z : Y) (hz : z ∈ range (f i)) : IsConnected (f i ⁻¹' {z}) := by
    obtain ⟨x, rfl⟩ := hz
    have e : f i ⁻¹' {f i x} = {x} := by
      ext y
      exact ⟨fun hy ↦ (emb i).injective hy, fun hy ↦ congrArg (f i) hy⟩
    rw [e]
    exact isConnected_singleton
  exact .maps f (.of_closed (fun i ↦ (emb i).continuous) (fun i ↦ (emb i).isClosedMap))
    (h.filled (fun i ↦ (emb i).isProperMap) fib) cover

/-- A finite closed cover by simply connected branches with a triangular
incidence certificate. No attachment order is required. -/
theorem Covered.of_branches {ι : Type} [Finite ι] {B : ι → Set Y}
    (closed : ∀ i, IsClosed (B i)) (simple : ∀ i, SimplyConnectedSpace (B i))
    (localPath : ∀ i, LocallyPathConnectedSpace (B i)) (h : Triangulated B)
    (cover : K ⊆ ⋃ i, B i) : Covered K := by
  let f (i : ι) : B i → Y := Subtype.val
  have eq : (fun i ↦ range (f i)) = B := by
    funext i
    ext z
    exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  let := simple
  let := localPath
  refine .of_embeddings (f := f) (fun i ↦ (closed i).isClosedEmbedding_subtypeVal) (eq.symm ▸ h) ?_
  exact (show K ⊆ ⋃ i, (fun i ↦ range (f i)) i by rw [eq]; exact cover)

/-- On a manifold, small simply connected charts are automatic. -/
theorem Covered.vanishing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] (h : Covered K) (hne : K.Nonempty) : VanishingLoops K := by
  obtain ⟨f, b, h, cover⟩ := h
  refine h.vanishing ?_ b hne cover
  intro y
  obtain ⟨U, hu, hy, _, hU⟩ := contractible_chart_inside E y univ_mem
  exact ⟨U, hu, hy, inferInstance⟩

/-! ## Recovering simple connectivity of the pieces from dense open cells -/

private theorem local_section [LocallyPathConnectedSpace Y] {U : Set Y}
    (hu : IsOpen U) [SimplyConnectedSpace U] {x : Y} (hx : x ∈ U)
    (p : Endpoint.Class o) (hp : p.dest = x) : ∃ t : Y → Endpoint.Class o,
    ContinuousOn t U ∧ (∀ z ∈ U, (t z).dest = z) ∧ t x = p := by
  subst x
  let := hu.locallyPathConnectedSpace
  let j : C(U, Y) := ⟨_, continuous_subtype_val⟩
  let a : U := ⟨p.dest, hx⟩
  obtain ⟨g, hg, he, eq⟩ := Endpoint.lift j a p.route
  let t := Function.extend Subtype.val g (fun _ ↦ p)
  have eg (z : U) : t z.val = g z := Subtype.val_injective.extend_apply _ _ z
  refine ⟨t, continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun z ↦ (eg z).symm),
    fun z hz ↦ (congrArg Endpoint.Class.dest (eg ⟨z, hz⟩)).trans (he ⟨z, hz⟩), ?_⟩
  exact (eg a).trans ((eq a (.refl _)).trans
    (congrArg (Endpoint.Class.mk p.dest) (Path.Homotopic.Quotient.trans_refl p.route)))

/-- Extend the section of path classes from a dense simply connected open.
It suffices that its intersection with each small connected chart be connected. -/
theorem simple_of_dense (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] {S : Set Y} (hs : IsOpen S) (hd : Dense S)
    [SimplyConnectedSpace S]
    (h : ∀ V : Set Y, IsOpen V → IsConnected V → IsPreconnected (V ∩ S)) :
    SimplyConnectedSpace Y := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  have cs : IsConnected S := isConnected_iff_connectedSpace.mpr inferInstance
  have : ConnectedSpace Y := connectedSpace_iff_univ.mpr (hd.closure_eq ▸ cs.closure)
  have small (y : Y) (N : Set Y) (hn : N ∈ 𝓝 y) :
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧ SimplyConnectedSpace V := by
    obtain ⟨V, hv, hy, sub, _⟩ := contractible_chart_inside E y hn
    exact ⟨V, hv, hy, sub, inferInstance⟩
  have sc (y : Y) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V := by
    obtain ⟨V, hv, hy, _, hV⟩ := small y univ univ_mem
    exact ⟨V, hv, hy, hV⟩
  obtain ⟨o, ho⟩ := cs.nonempty
  obtain ⟨s, cont, dest, _⟩ := local_section hs ho (⟨o, .refl _⟩ : Endpoint.Class o) rfl
  have charts (y : Y) : ∃ (V : Set Y) (t : Y → Endpoint.Class o),
      IsOpen V ∧ y ∈ V ∧ ContinuousOn t V ∧ (∀ z ∈ V, (t z).dest = z) ∧ EqOn t s (V ∩ S) := by
    obtain ⟨V, hv, hy, hV⟩ := sc y
    obtain ⟨z, hz⟩ := hd.inter_open_nonempty V hv ⟨y, hy⟩
    obtain ⟨t, ct, et, eq⟩ := local_section hv hz.1 (s z) (dest z hz.2)
    exact ⟨V, t, hv, hy, ct, et, (Endpoint.separated sc).eqOn_of_comp_eqOn (Endpoint.local_inj sc)
      (h V hv (isConnected_iff_connectedSpace.mpr inferInstance))
      (ct.mono inter_subset_left) (cont.mono inter_subset_right)
      (fun w hw ↦ (et w hw.1).trans (dest w hw.2).symm) hz eq⟩
  choose V t op mem ct et eq using charts
  let l (y : Y) := t y y
  have cl : Continuous l := by
    refine continuous_iff_continuousAt.mpr fun y ↦
      ((ct y).continuousAt ((op y).mem_nhds (mem y))).congr ?_
    filter_upwards [(op y).mem_nhds (mem y)] with z hz
    obtain ⟨U, hu, hzU, sub, _⟩ := small z (V y ∩ V z)
      (((op y).inter (op z)).mem_nhds ⟨hz, mem z⟩)
    obtain ⟨w, hw, hwS⟩ := hd.inter_open_nonempty U hu ⟨z, hzU⟩
    exact (Endpoint.separated sc).eqOn_of_comp_eqOn (Endpoint.local_inj sc)
      (isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace U)).isPreconnected
      ((ct y).mono (sub.trans inter_subset_left)) ((ct z).mono (sub.trans inter_subset_right))
      (fun u h ↦ (et y u (sub h).1).trans (et z u (sub h).2).symm) hw
      ((eq y ⟨(sub hw).1, hwS⟩).trans (eq z ⟨(sub hw).2, hwS⟩).symm) hzU
  refine simply_connected_iff_loops_nullhomotopic.mpr
    ⟨PathConnectedSpace.of_locallyPathConnectedSpace, fun x γ ↦ ?_⟩
  exact Path.Homotopic.Quotient.eq.mp (Endpoint.map_eq_one sc (ContinuousMap.id Y)
    l cl (fun y ↦ et y y (mem y)) x (FundamentalGroup.fromPath (.mk γ)))

end FibreNerve

/-! ## Algebraic branches, including branches defined over a single complex point -/

namespace FibreNerve

variable {S Y Z : Scheme.{0}} {π : Y ⟶ S} {s : S.pt ℂ} {ρ : Z ⟶ S}

section Cells

variable {k : Type} [Field k] {p : Y ⟶ Sp k} [Smooth p] (b : (Sp k).pt ℂ)

/-- A dense Zariski open in a smooth pure-dimensional branch suffices for
testing simple connectivity. The omitted set may contain divisors. -/
theorem simple_of_open {n : ℕ} (dim : ∀ y, p.rdim y = n)
    (i : Z ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) {q : Z ⟶ Sp k}
    (w : i ≫ p = q) [SimplyConnectedSpace (q.An b)] : SimplyConnectedSpace (p.An b) := by
  have pure : PureDim (p.An b) n := by
    intro x
    rw [← dim x.val.support]
    exact (p.smoothAt _).hasDim_an
  obtain ⟨_chart, hc, _⟩ := compatible_space pure
  have op := i.isOpenEmbedding.isOpen_range
  have ho : IsOpen (locus i p b) := op.preimage (p.anSupport b).continuous
  have hd : Dense (locus i p b) := p.dense_anSupport_open b op hi
  have : SimplyConnectedSpace (locus i p b) := by
    unfold locus
    rw [← i.range_an_support w]
    let e := (i.isOpenEmbedding_an (s := b) w).isEmbedding.toHomeomorph
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  apply simple_of_dense (Cn n) ho hd
  intro V hv hv'
  apply preconnected_off_analytic (E := Cn n) hv hv'.isPreconnected ho (fun z _ ↦ hd z)
  intro y _
  obtain ⟨a, ha, hn, hr⟩ := equation_of_open op hi y
  refine ⟨a, contMDiffAt_iff.mpr ⟨ha.continuousAt, ?_⟩, hn, hr⟩
  have ha' : HolAt a ((chartAt (Cn n) y).symm (chartAt (Cn n) y y)) := by
    rw [(chartAt (Cn n) y).left_inv (mem_chart_source _ _)]
    exact ha
  exact (ha'.comp (hc.backward y)).analyticAt.contDiffAt.contDiffWithinAt

/-- A smooth branch with a dense affine-space cell requires no topological
input at all. Its dimension is also read off from the cell. -/
theorem simple_of_affine_cell {J : Type} [Finite J] (i : 𝔸(J; Sp k) ⟶ Y)
    [IsOpenImmersion i] (hi : DenseRange i) (w : i ≫ p = (𝔸(J; Sp k) ↘ Sp k)) :
    SimplyConnectedSpace (p.An b) := by
  have dim (y : Y) : p.rdim y = Nat.card J := by
    refine hi.induction_on y
      (isClosed_eq p.isLocallyConstant_rdim.continuous continuous_const) (fun z ↦ ?_)
    have hz : (i ≫ p).rdim z = Nat.card J := by rw [w, AffineSpace.rdim]
    rwa [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add] at hz
  have : SimplyConnectedSpace ((𝔸(J; Sp k) ↘ Sp k).An b) :=
    (AffineSpace.anHomeomorph J b).toHomotopyEquiv.simplyConnectedSpace
  exact simple_of_open b dim i hi w

end Cells

section Supports

open Scheme.IdealSheafData

variable {k : Type} [Field k] [IsAlgClosed k] (p : Y ⟶ Sp k) [LocallyOfFiniteType p]
    (b : (Sp k).pt ℂ)

/-- Connected closed strata remain connected upon passage to complex points.
Applying comparison to the reduced closed subscheme also handles nilpotents. -/
theorem connected_support (C : Set Y) (hc : IsClosed C) (h : _root_.IsConnected C) :
    _root_.IsConnected (p.anSupport b ⁻¹' C) := by
  let i := (vanishingIdeal (⟨C, hc⟩ : TopologicalSpace.Closeds Y)).subschemeι
  have ran : range i = C := by
    unfold i
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have conn := i.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp (ran.symm ▸ h))
  have := ((i ≫ p).connected_an_iff b).mpr conn
  rw [← ran, ← i.range_an_support rfl]
  exact isConnected_range (i.continuous_an rfl)

/-- It suffices to perform the edge and triangle tests in the Zariski topology. -/
theorem Triangulated.anSupport {I : Type*} {B : I → Set Y} (closed : ∀ i, IsClosed (B i))
    (h : Triangulated B) : Triangulated fun i ↦ p.anSupport b ⁻¹' B i :=
  h.preimage (p.anSupport b) (connected_support p b) closed

end Supports

private def pointFibre (r : Z ⟶ Y) (w : r ≫ π = ρ) (x : π.An s) :
    ↥(r.an w ⁻¹' {x}) ≃ₜ r.An x.val where
  toFun z := ⟨z.val.val, congrArg Subtype.val (show r.an w z.val = x from z.property)⟩
  invFun z := ⟨⟨z.val, by rw [← w, Scheme.pt.pt_comp, z.property, x.property]⟩,
    Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def overComplex (π : Y ⟶ S) (s : S.pt ℂ) :
    (pullback.snd π s.hom).An (Sp.pt (.id ℂ)) ≃ₜ π.An s :=
  (IsPullback.of_hasPullback π s.hom).anHomeomorph (by
    apply Scheme.pt.ext
    change (Sp.map (RingHom.id ℂ) ≫ s.hom : Sp ℂ ⟶ S) = s.hom
    rw [Sp.map_id, Category.id_comp])

/-- Check connectedness on a scheme fibre, even when the ambient analytification
is relative to a chosen complex point of a nontrivial base. -/
theorem connected_fibre_iff (r : Z ⟶ Y) [LocallyOfFiniteType r] (w : r ≫ π = ρ)
    (x : π.An s) : IsConnected (r.an w ⁻¹' {x}) ↔ ConnectedSpace ↥(pullback r x.val.hom) :=
  isConnected_iff_connectedSpace.trans ((pointFibre r w x).connectedSpace_iff.trans
    (r.connected_an_fiber x.val))

/-- Branches need only be defined on the geometric fibre over `x`. They do not
need to spread out to the ground field of the resolution. -/
theorem Covered.of_geometricFibre (r : Z ⟶ Y) [IsProjective r] (w : r ≫ π = ρ)
    (x : π.An s) [T2Space (ρ.An s)]
    (h : Covered (univ : Set ((pullback.snd r x.val.hom).An (Sp.pt (.id ℂ))))) :
    Covered (r.an w ⁻¹' {x}) := by
  have := IsProjective.isProper r
  let K := r.an w ⁻¹' {x}
  have hk : IsClosed K := ((r.isProperMap_an w).isCompact_preimage isCompact_singleton).isClosed
  let e := (overComplex r x.val).trans (pointFibre r w x).symm
  let g := (Subtype.val : K → ρ.An s) ∘ e
  have ran : g '' univ = K := by
    ext y
    constructor
    · rintro ⟨a, _, rfl⟩
      exact (e a).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  change Covered K
  rw [← ran]
  exact h.image g (hk.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding)

private theorem relative_lpc (π : Y ⟶ S) [IsQuasiProjective π] (s : S.pt ℂ) :
    LocallyPathConnectedSpace (π.An s) := by
  have := analytic_lpc (pullback.snd π s.hom) (Sp.pt (.id ℂ))
  exact (overComplex π s).locallyPathConnectedSpace

variable [IsQuasiProjective π] {A : Set (π.An s)} {I : Type} [Finite I] {W : I → Scheme.{0}}

/-- Projective parametrizations can have singular images. For the incidence test
on those images one needs only connected scheme fibres over points in the image. -/
theorem Covered.of_projective (g : ∀ i, W i ⟶ Y) [∀ i, IsProjective (g i)]
    (simple : ∀ i, SimplyConnectedSpace ((g i ≫ π).An s))
    (fib : ∀ i (y : π.An s), y ∈ range ((g i).an (π' := π) rfl) →
      ConnectedSpace ↥(pullback (g i) y.val.hom))
    (ht : Triangulated fun i ↦ range ((g i).an (s := s) (π' := π) rfl))
    (cover : A ⊆ ⋃ i, range ((g i).an (π' := π) rfl)) : Covered A := by
  let f (i : I) := (g i).an (s := s) (π' := π) rfl
  let := simple
  have loc (i : I) : LocallyPathConnectedSpace ((g i ≫ π).An s) := by
    have := IsProjective.isQuasiProjective (g i)
    exact relative_lpc _ _
  have prop (i : I) : IsProperMap (f i) := by
    have := IsProjective.isProper (g i)
    exact (g i).isProperMap_an rfl
  have con (i : I) (y : π.An s) (hy : y ∈ range (f i)) : IsConnected (f i ⁻¹' {y}) := by
    have := IsProjective.isQuasiProjective (g i)
    have := IsQuasiProjective.locallyOfFiniteType (g i)
    exact (connected_fibre_iff (g i) rfl y).mpr (fib i y hy)
  exact .maps f (.of_closed (fun i ↦ (prop i).continuous) (fun i ↦ (prop i).isClosedMap))
    (ht.filled prop con) cover

/-- For closed subschemes use just the supports. Properness, the singleton
fibres and local path connectivity need no separate verification. -/
theorem Covered.of_closedImmersions (g : ∀ i, W i ⟶ Y) [∀ i, IsClosedImmersion (g i)]
    (simple : ∀ i, SimplyConnectedSpace ((g i ≫ π).An s))
    (ht : Triangulated fun i ↦ (π.anSupport s) ⁻¹' range (g i))
    (cover : A ⊆ ⋃ i, (π.anSupport s) ⁻¹' range (g i)) : Covered A := by
  let f (i : I) := (g i).an (s := s) (π' := π) rfl
  let := simple
  have loc (i : I) : LocallyPathConnectedSpace ((g i ≫ π).An s) := by
    have := IsProjective.of_isClosedImmersion (g i)
    have := IsProjective.isQuasiProjective (g i)
    exact relative_lpc _ _
  have ran (i : I) : range (f i) = (π.anSupport s) ⁻¹' range (g i) :=
    (g i).range_an_support rfl
  refine .of_embeddings (f := f) (fun i ↦ (g i).isClosedEmbedding_an rfl) ?_ ?_
  · simpa only [ran] using ht
  · simpa only [ran] using cover

/-- An algebraic sufficient condition on a scheme fibre over an algebraically
closed field. Use closed smooth branches with a dense affine-space cell of
possibly varying dimension, and check incidences on their Zariski supports. -/
inductive CellCover {k : Type} [Field k] (p : Y ⟶ Sp k) : Prop where
  | mk {I : Type} [Finite I] {W : I → Scheme.{0}} (g : ∀ i, W i ⟶ Y)
      [∀ i, IsClosedImmersion (g i)] [∀ i, Smooth (g i ≫ p)]
      {n : I → ℕ} (a : ∀ i, 𝔸(Fin (n i); Sp k) ⟶ W i) [∀ i, IsOpenImmersion (a i)]
      (dense : ∀ i, DenseRange (a i))
      (base : ∀ i, a i ≫ (g i ≫ p) = (𝔸(Fin (n i); Sp k) ↘ Sp k))
      (tri : Triangulated fun i ↦ range (g i)) (cover : ∀ y : Y, ∃ i, y ∈ range (g i)) :
      CellCover p

/-- The algebraic test supplies the full topological certificate. -/
theorem CellCover.covered {k : Type} [Field k] [IsAlgClosed k] {p : Y ⟶ Sp k}
    [IsQuasiProjective p] (b : (Sp k).pt ℂ) (h : CellCover p) :
    Covered (univ : Set (p.An b)) := by
  obtain ⟨g, a, dense, base, tri, cover⟩ := h
  have := IsQuasiProjective.locallyOfFiniteType p
  refine .of_closedImmersions g (fun i ↦ simple_of_affine_cell b (a i) (dense i) (base i))
    (tri.anSupport p b (fun i ↦ (g i).isClosedEmbedding.isClosed_range)) ?_
  exact fun z _ ↦ mem_iUnion.mpr (cover (p.anSupport b z))

omit [IsQuasiProjective π] in
/-- A test only on the scheme fibre of a projective morphism. -/
theorem CellCover.fibre (r : Z ⟶ Y) [IsProjective r] (w : r ≫ π = ρ)
    (x : π.An s) [T2Space (ρ.An s)] (h : CellCover (pullback.snd r x.val.hom)) :
    Covered (r.an w ⁻¹' {x}) := by
  have := IsProjective.isQuasiProjective (pullback.snd r x.val.hom)
  exact .of_geometricFibre r w x (h.covered (Sp.pt (.id ℂ)))

end FibreNerve

open Q478.Twelve.LegendreProduct.PolarizedOrbit WeightOneChart

variable {K : Type} [Field K] {U X : Scheme.{0}} {f : X ⟶ Sp K} [LocallyOfFiniteType f]
    {i : U ⟶ X} [IsOpenImmersion i] {s : (Sp K).pt ℂ} {u : U ⟶ Sp K}
    {M : Resolution.Model u} {r : M.Y ⟶ X} {n m d : ℕ}
    {e : f.An s → Cn m} {p : Cn m → PeriodTarget d}

/-- The §6 conclusion for the polarized weight-one projection, replacing the
Takayama comparison by incidence data on the exceptional fibres alone. -/
theorem nerve_flag_atlas (hr : M.Resolves i f r) (hi : DenseRange i)
    (hd : ∀ z, u.rdim z = n) (he : Ambient e (locus i f s))
    (hn : ∀ x ∉ locus i f s, NormalProjectionAt he.embed.continuous (locus i f s) x)
    (hc : ∀ x ∉ locus i f s, FibreNerve.Covered (r.an hr.over ⁻¹' {x}))
    (hf : ∀ P, {z ∈ range e | p z = P}.Finite)
    (h : ∀ y, MarkedAt ((p ∘ e) ∘ r.an hr.over) y) :
    FiniteFlagAtlas (range e) p := by
  apply normal_flag_atlas hr hi hd he hn _ hf h
  intro x hx
  obtain ⟨_chart, _, _⟩ := model_charts M s hd
  obtain ⟨_, _, _, surj, _⟩ := analytic_resolution hr s hi
  exact (hc x hx).vanishing (Cn n) (surj x)

/-- In particular the entire loop input for the atlas can be checked using
algebraic data over each exceptional geometric point, independently. -/
theorem cell_flag_atlas (hr : M.Resolves i f r) (hi : DenseRange i)
    (hd : ∀ z, u.rdim z = n) (he : Ambient e (locus i f s))
    (hn : ∀ x ∉ locus i f s, NormalProjectionAt he.embed.continuous (locus i f s) x)
    (hc : ∀ x ∉ locus i f s, FibreNerve.CellCover (pullback.snd r x.val.hom))
    (hf : ∀ P, {z ∈ range e | p z = P}.Finite)
    (h : ∀ y, MarkedAt ((p ∘ e) ∘ r.an hr.over) y) :
    FiniteFlagAtlas (range e) p := by
  have := hr.projective
  have := IsQuasiProjective.isSeparated M.π
  exact nerve_flag_atlas hr hi hd he hn (fun x hx ↦ (hc x hx).fibre r hr.over x) hf h

end Q478.Res.Glue
