import Q478.CoverGenerators
import PositiveRETGoodCover
import PositiveRETLocalSection
import PositiveRETBundleTransport

/-!
# §4.3. Finite generation of the based transport image

Work in the covering of frames. A path step is an actual path in the covering
and an arrow step is restricted to its source fibre. We compute the subgroup
of deck labels which can occur at the end of a based route. Only reachable
arrow components enter the construction, so no global connecting words or
connectedness of the groupoid are needed.
-/

noncomputable section
namespace Positive.PathGeneration
open Set Topology
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {X E R G : Type} [TopologicalSpace E] [Group G]
  {f : E → X} {a : G → E → E} {s : R → X} {L : R → E → E}

/-- The deck action data in `ret_bundle_transport`. -/
structure Deck (f : E → X) (a : G → E → E) : Prop where
  cont : ∀ g, Continuous (a g)
  proj : ∀ g x, f (a g x) = f x
  free : ∀ x, Function.Injective (fun g => a g x)
  fibre : ∀ x y, f x = f y → ∃ g, a g x = y
  one : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g * h) x = a g (a h x)

/-- A step on an arrow may only start above its source. Reversal traverses
that same lifted edge in the opposite direction. -/
inductive Route (f : E → X) (s : R → X) (L : R → E → E) : E → E → Prop
  | path {x y} : Joined x y → Route f s L x y
  | arrow (r : R) (x : E) : f x = s r → Route f s L x (L r x)
  | symm {x y} : Route f s L x y → Route f s L y x
  | trans {x y z} : Route f s L x y → Route f s L y z → Route f s L x z

/-- Equivariance is used only on the source fibres. -/
def Equivariant (f : E → X) (a : G → E → E) (s : R → X) (L : R → E → E) : Prop :=
  ∀ r g x, f x = s r → L r (a g x) = a g (L r x)

/-- Moving the arrow along a path admits simultaneous transports of both endpoints. -/
def Slides [TopologicalSpace R] (f : E → X) (s : R → X) (L : R → E → E) : Prop :=
  ∀ {r u}, Path r u → ∀ x, f x = s r →
    ∃ y, f y = s u ∧ Joined x y ∧ Joined (L r x) (L u y)

namespace Deck
variable (D : Deck f a) (hL : Equivariant f a s L)

include D in
theorem untranslate {x y : E} {g h : G} (p : Joined (a g x) (a h y)) :
    Joined x (a (g⁻¹ * h) y) := by
  simpa only [← D.mul, inv_mul_cancel, D.one] using p.map (D.cont g⁻¹)

/-- Deck labels obtained by ordinary based loops. -/
def pathGroup (b : E) : Subgroup G where
  carrier := {g | Joined b (a g b)}
  one_mem' := by change Joined b (a 1 b); rw [D.one]
  mul_mem' := by
    intro g h hg hh
    change Joined b (a (g * h) b)
    rw [D.mul]
    exact Joined.trans hg (Joined.map hh (D.cont g))
  inv_mem' := by
    intro g hg
    change Joined b (a g⁻¹ b)
    simpa only [← D.mul, inv_mul_cancel, D.one] using (Joined.symm hg).map (D.cont g⁻¹)

include D hL in
theorem translate {x y : E} (p : Route f s L x y) (g : G) :
    Route f s L (a g x) (a g y) := by
  induction p with
  | path h => exact .path (h.map (D.cont g))
  | arrow r x h =>
    rw [← hL r g x h]
    exact .arrow r _ ((D.proj g x).trans h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

/-- Exactly the deck labels of based paths with interspersed arrows. -/
def loopGroup (b : E) : Subgroup G where
  carrier := {g | Route f s L b (a g b)}
  one_mem' := by change Route f s L b (a 1 b); rw [D.one]; exact .path (.refl _)
  mul_mem' := by
    intro g h hg hh
    change Route f s L b (a (g * h) b)
    rw [D.mul]
    exact Route.trans hg (D.translate hL hh g)
  inv_mem' := by
    intro g hg
    change Route f s L b (a g⁻¹ b)
    simpa only [← D.mul, inv_mul_cancel, D.one] using D.translate hL (Route.symm hg) g⁻¹

theorem mem_loopGroup_iff (b : E) (g : G) :
    g ∈ D.loopGroup hL b ↔ Route f s L b (a g b) := Iff.rfl

variable [TopologicalSpace X]

/-- The local group really is the set of endpoint labels of lifted loops. -/
theorem mem_pathGroup_iff (hf : IsCoveringMap f) (b : E) (g : G) :
    g ∈ D.pathGroup b ↔ ∃ p : Path (f b) (f b),
      hf.liftPath p.toContinuousMap b p.source 1 = a g b := by
  constructor
  · rintro ⟨p⟩
    let q : Path (f b) (f b) := ⟨⟨f ∘ p, hf.continuous.comp p.continuous⟩,
      congrArg f p.source, (congrArg f p.target).trans (D.proj g b)⟩
    refine ⟨q, ?_⟩
    have he : p.toContinuousMap = hf.liftPath q.toContinuousMap b q.source :=
      (hf.eq_liftPath_iff' q.source).mpr ⟨rfl, p.source⟩
    rw [← he]
    exact p.target
  · rintro ⟨p, hp⟩
    exact ⟨⟨hf.liftPath p.toContinuousMap b p.source, hf.liftPath_zero _ _ _, hp⟩⟩

/-- Lifting a change of base point identifies the two loop images by conjugation. -/
theorem pathGroup_conjugate (hf : IsCoveringMap f) {x y : E} (h : Joined (f x) (f y)) :
    ∃ d : G, D.pathGroup y = (D.pathGroup x).map (MulAut.conj d).toMonoidHom := by
  obtain ⟨p⟩ := h
  obtain ⟨z,hz,hz0⟩ := hf.exists_path_lifts p.toContinuousMap x p.source
  obtain ⟨d,hd⟩ := D.fibre (z 1) y ((congrFun hz 1).trans p.target)
  have q : Joined x (z 1) := ⟨⟨z,hz0,rfl⟩⟩
  have hq : Joined (a d x) y := hd ▸ q.map (D.cont d)
  refine ⟨d, Subgroup.ext fun g => ?_⟩
  constructor
  · intro hg
    have hp := hq.trans (Joined.trans hg (hq.symm.map (D.cont g)))
    rw [← D.mul] at hp
    refine ⟨d⁻¹ * (g * d), D.untranslate hp, ?_⟩
    change d * (d⁻¹ * (g * d)) * d⁻¹ = g
    rw [mul_inv_cancel_left, mul_inv_cancel_right]
  · rintro ⟨k, hk, rfl⟩
    change Joined y (a (d * k * d⁻¹) y)
    refine hq.symm.trans ((Joined.map hk (D.cont d)).trans ?_)
    have hh := hq.map (D.cont (d * k * d⁻¹))
    rw [← D.mul, inv_mul_cancel_right, D.mul] at hh
    exact hh

theorem pathGroup_fg_of_joined (hf : IsCoveringMap f) {x y : E} (h : Joined (f x) (f y))
    (hfg : (D.pathGroup x).FG) : (D.pathGroup y).FG := by
  obtain ⟨d,hd⟩ := D.pathGroup_conjugate hf h
  obtain ⟨S, he, hS⟩ := (Subgroup.fg_iff _).mp hfg
  rw [hd, ← he, MonoidHom.map_closure]
  exact (Subgroup.fg_iff _).mpr ⟨_, rfl, hS.image _⟩

end Deck

variable [TopologicalSpace X] [TopologicalSpace R]

/-- Reachable components of objects, respectively arrows. -/
abbrev Objects (f : E → X) (s : R → X) (L : R → E → E) (b : E) :=
  {i : ZerothHomotopy X // ∃ x, ZerothHomotopy.mk (f x) = i ∧ Route f s L b x}

abbrev Arrows (f : E → X) (s : R → X) (L : R → E → E) (b : E) :=
  {i : ZerothHomotopy R // ∃ r x, ZerothHomotopy.mk r = i ∧ f x = s r ∧ Route f s L b x}

/-- Path lifting on the source projection transports both ends of a lifted arrow.
The continuous map on composable pairs is precisely the one in RET. -/
theorem slides_of_continuous (hf : IsCoveringMap f) (hs : Continuous s)
    (hc : Continuous (fun z : {p : R × E // f p.2 = s p.1} => L z.val.1 z.val.2)) :
    Slides f s L := by
  intro r u p x hx
  let q := p.map hs
  obtain ⟨z, hz, hz0⟩ := hf.exists_path_lifts q.toContinuousMap x (q.source.trans hx.symm)
  have h (t : unitInterval) : f (z t) = s (p t) := congrFun hz t
  refine ⟨z 1, (h 1).trans (congrArg s p.target), ⟨⟨z, hz0, rfl⟩⟩, ?_⟩
  have hcont : Continuous (fun t => L (p t) (z t)) :=
    hc.comp ((p.continuous.prodMk z.continuous).subtype_mk h)
  exact ⟨⟨⟨_, hcont⟩, by change L (p 0) (z 0) = _; rw [p.source, hz0],
    by change L (p 1) (z 1) = _; rw [p.target]⟩⟩

/-- A choice of one *reachable* frame per component, based at `b`. -/
structure Anchors (f : E → X) (s : R → X) (L : R → E → E) (b : E) where
  pt : Objects f s L b → E
  index : ∀ i, ZerothHomotopy.mk (f (pt i)) = i.val
  reach : ∀ i, Route f s L b (pt i)
  base : ∃ i, pt i = b

variable {b : E}
omit [TopologicalSpace R] in
theorem anchors_exist (f : E → X) (s : R → X) (L : R → E → E) (b : E) :
    Nonempty (Anchors f s L b) := by
  classical
  let j : Objects f s L b := ⟨_, b, rfl, .path (.refl b)⟩
  have h (i : Objects f s L b) : ∃ x, ZerothHomotopy.mk (f x) = i.val ∧
      Route f s L b x ∧ (i = j → x = b) := by
    by_cases hi : i = j
    · subst i
      exact ⟨b, rfl, .path (.refl b), fun _ => rfl⟩
    obtain ⟨x, h, hx⟩ := i.property
    exact ⟨x, h, hx, fun he => (hi he).elim⟩
  choose v hi hr hb using h
  exact ⟨⟨v, hi, hr, j, hb j rfl⟩⟩

namespace Anchors
variable (V : Anchors f s L b) (D : Deck f a) (hL : Equivariant f a s L)

omit [TopologicalSpace R] in
include D in
/-- Labels for all frames above a reachable component come from path lifting. -/
theorem coords (hf : IsCoveringMap f) {x : E} (hx : Route f s L b x) :
    ∃ i g, Joined (a g (V.pt i)) x := by
  let i : Objects f s L b := ⟨_, x, rfl, hx⟩
  have he : ZerothHomotopy.mk (f (V.pt i)) = ZerothHomotopy.mk (f x) := V.index i
  have hp : Joined (f (V.pt i)) (f x) := Quotient.exact he
  obtain ⟨p⟩ := hp
  obtain ⟨z, hz, hz0⟩ := hf.exists_path_lifts p.toContinuousMap (V.pt i) p.source
  obtain ⟨g, hg⟩ := D.fibre (z 1) x ((congrFun hz 1).trans p.target)
  have h : Joined (V.pt i) (z 1) := ⟨⟨z, hz0, rfl⟩⟩
  exact ⟨i, g, hg ▸ h.map (D.cont g)⟩

/-- A representative and its label, closed with the two anchor frames. -/
def Represents (c : Arrows f s L b) (g : G) : Prop :=
  ∃ r x i j, ZerothHomotopy.mk r = c.val ∧ f x = s r ∧
    Joined (V.pt i) x ∧ Joined (a g (V.pt j)) (L r x)

include D hL in
theorem exists_rep (hf : IsCoveringMap f) (c : Arrows f s L b) :
    ∃ g : G, V.Represents (a := a) c g := by
  obtain ⟨r, x, hr, hx, hb⟩ := c.property
  obtain ⟨i, g, hi⟩ := V.coords D hf hb
  obtain ⟨j, h, hj⟩ := V.coords D hf (hb.trans (.arrow r x hx))
  refine ⟨g⁻¹ * h, r, a g⁻¹ x, i, j, hr, (D.proj _ _).trans hx, ?_, ?_⟩
  · simpa only [← D.mul, inv_mul_cancel, D.one] using hi.map (D.cont g⁻¹)
  · rw [D.mul, hL _ _ _ hx]
    exact hj.map (D.cont g⁻¹)

omit [TopologicalSpace R] in
include D in
/-- A change of path to an anchor is an ordinary local loop. -/
private theorem path_difference (hf : IsCoveringMap f) {K : Subgroup G}
    (hk : ∀ i, D.pathGroup (V.pt i) ≤ K) {i j : Objects f s L b} {g h : G}
    (p : Joined (a g (V.pt i)) (a h (V.pt j))) : g⁻¹ * h ∈ K := by
  have eq := ZerothHomotopy.sound (p.map hf.continuous).somePath
  rw [D.proj, D.proj, V.index, V.index] at eq
  have : i = j := Subtype.ext eq
  subst j
  exact hk i (D.untranslate p)

variable {arrow : Arrows f s L b → G}
  (hr : ∀ c, V.Represents (a := a) c (arrow c))

include D hL hr in
/-- One representative per reachable arrow component suffices. Both endpoint
adjustments are genuine paths in the frame cover. -/
theorem move (hs : Slides f s L) (r : R) (x : E) (hx : f x = s r)
    (hb : Route f s L b x) :
    ∃ i j c g, Joined (a g (V.pt i)) x ∧ Joined (a (g * arrow c) (V.pt j)) (L r x) := by
  let c : Arrows f s L b := ⟨_, r, x, rfl, hx, hb⟩
  obtain ⟨r₀, y, i, j, he, hy, hi, hj⟩ := hr c
  have hp : Joined r₀ r := Quotient.exact he
  obtain ⟨z, hz, p, q⟩ := hs hp.somePath y hy
  obtain ⟨g, hg⟩ := D.fibre z x (hz.trans hx.symm)
  refine ⟨i, j, c, g, hg ▸ (hi.trans p).map (D.cont g), ?_⟩
  rw [D.mul, ← hg, hL _ _ _ hz]
  exact (hj.trans q).map (D.cont g)

include D hL hr in
/-- Decompose an arbitrary lifted route. At a junction we choose coordinates
by lifting a path from its anchor. No decomposition of a global loop is input. -/
theorem difference (hf : IsCoveringMap f) (hs : Slides f s L) {K : Subgroup G}
    (hk : ∀ i, D.pathGroup (V.pt i) ≤ K) (ha : ∀ c, arrow c ∈ K)
    {x y : E} (p : Route f s L x y) (hb : Route f s L b x)
    {i j : Objects f s L b} {g h : G}
    (hi : Joined (a g (V.pt i)) x) (hj : Joined (a h (V.pt j)) y) : g⁻¹ * h ∈ K := by
  induction p generalizing i j g h with
  | path p => exact V.path_difference D hf hk (hi.trans (p.trans hj.symm))
  | arrow r x hx =>
    obtain ⟨u, v, c, d, hu, hv⟩ := V.move D hL hr hs r x hx hb
    have h₁ := V.path_difference D hf hk (hi.trans hu.symm)
    have h₂ := V.path_difference D hf hk (hv.trans hj.symm)
    have hm := K.mul_mem (K.mul_mem h₁ (ha c)) h₂
    rwa [mul_assoc g⁻¹ d, mul_assoc, mul_inv_cancel_left] at hm
  | symm p ih =>
    simpa only [mul_inv_rev, inv_inv] using K.inv_mem (ih (hb.trans p.symm) hj hi)
  | trans p q ih ik =>
    obtain ⟨k, d, hd⟩ := V.coords D hf (hb.trans p)
    simpa only [mul_assoc, mul_inv_cancel_left] using
      K.mul_mem (ih hb hi hd) (ik (hb.trans p) hd hj)

open Q478.Cover

include D hL hr in
/-- The words of `Q478.Cover` are precisely the actual based loop labels. -/
theorem word_iff (hf : IsCoveringMap f) (hs : Slides f s L)
    {J : Objects f s L b → Type} (gen : ∀ i, J i → G)
    (hgen : ∀ i, Subgroup.closure (range (gen i)) = D.pathGroup (V.pt i)) (g : G) :
    TransportWord gen arrow g ↔ Route f s L b (a g b) := by
  have head (i) : Subgroup.closure (range (gen i)) ≤ D.loopGroup hL b := by
    rw [hgen]
    intro d hd
    exact ((V.reach i).trans (.path hd)).trans (D.translate hL (V.reach i).symm d)
  have edge (c) : arrow c ∈ D.loopGroup hL b := by
    obtain ⟨r,x,i,j,_,hx,hi,hj⟩ := hr c
    exact ((((V.reach i).trans (.path hi)).trans (.arrow r x hx)).trans
      (.path hj.symm)).trans (D.translate hL (V.reach j).symm _)
  constructor
  · intro w
    change g ∈ D.loopGroup hL b
    induction w with
    | unit => exact (D.loopGroup hL b).one_mem
    | chart i _ h => exact head i h
    | moved i j c _ _ hi hj => exact mul_mem (mul_mem (head i hi) (edge c)) (inv_mem (head j hj))
    | representative c => exact edge c
    | compose _ _ _ _ ih ik => exact mul_mem ih ik
    | reverse _ _ ih => exact inv_mem ih
  · intro p
    obtain ⟨i, hi⟩ := V.base
    have hk (j) : D.pathGroup (V.pt j) ≤ transportSubgroup gen arrow := by
      rw [← hgen]
      exact fun d hd => TransportWord.chart j d hd
    have h := V.difference D hL hr hf hs hk (fun c => TransportWord.representative c)
      p (.path (.refl _)) (i := i) (j := i) (g := 1) (h := g)
      (by rw [D.one, hi]) (by rw [hi])
    rw [inv_one, one_mul] at h
    exact h

end Anchors

namespace Deck
open Q478.Cover
variable (D : Deck f a) (hL : Equivariant f a s L)

include hL in
/-- Produce the local generators and the representative of every reachable arrow
component for the upstream interface, with both implications of realization. -/
theorem transport_words (hf : IsCoveringMap f) (hs : Slides f s L) (b : E)
    (hfg : ∀ v, Route f s L b v → (D.pathGroup v).FG) :
    ∃ (V : Anchors f s L b) (T : Objects f s L b → Set G) (arrow : Arrows f s L b → G),
      (∀ i, (T i).Finite) ∧ (∀ i, Subgroup.closure (T i) = D.pathGroup (V.pt i)) ∧
      (∀ c, V.Represents (a := a) c (arrow c)) ∧
      ∀ g, TransportWord (fun i => @Subtype.val G (· ∈ T i)) arrow g ↔ Route f s L b (a g b) := by
  obtain ⟨V⟩ := anchors_exist f s L b
  choose T ht hfin using fun i => (Subgroup.fg_iff _).mp (hfg _ (V.reach i))
  choose arrow hr using V.exists_rep D hL hf
  refine ⟨V, T, arrow, hfin, ht, hr, V.word_iff D hL hr hf hs _ ?_⟩
  intro i
  rw [Subtype.range_val, ht]

/-- §4.3. The *exact* based transport image is finitely generated. -/
theorem loopGroup_fg [Finite (ZerothHomotopy X)] [Finite (ZerothHomotopy R)]
    (hf : IsCoveringMap f) (hs : Slides f s L) (b : E)
    (hfg : ∀ v, Route f s L b v → (D.pathGroup v).FG) : (D.loopGroup hL b).FG := by
  obtain ⟨V, T, arrow, ht, _, _, hw⟩ := D.transport_words hL hf hs b hfg
  have : ∀ i, Finite (T i) := fun i => (ht i).to_subtype
  obtain ⟨S, hS, he⟩ := transportWord_finite_generators
    (fun i => @Subtype.val G (· ∈ T i)) arrow
  exact (Subgroup.fg_iff _).mpr ⟨S, Subgroup.ext fun g => (he g).symm.trans (hw g), hS⟩

/-- For locally path connected spaces it suffices to test one base frame per
reachable object component. Its choice need not be compatible with the arrows. -/
theorem loopGroup_fg_of_components [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace R]
    [Finite (ConnectedComponents X)] [Finite (ConnectedComponents R)]
    (hf : IsCoveringMap f) (hs : Slides f s L) (b : E)
    (hfg : ∀ i : Objects f s L b, ∃ v, ZerothHomotopy.mk (f v) = i.val ∧
      (D.pathGroup v).FG) : (D.loopGroup hL b).FG := by
  have : Finite (ZerothHomotopy X) := Finite.of_equiv (ConnectedComponents X)
    connectedComponentsEquivZerothHomotopy
  have : Finite (ZerothHomotopy R) := Finite.of_equiv (ConnectedComponents R)
    connectedComponentsEquivZerothHomotopy
  apply D.loopGroup_fg hL hf hs b
  intro x hx
  obtain ⟨v,hv,hg⟩ := hfg ⟨_,x,rfl,hx⟩
  exact D.pathGroup_fg_of_joined hf (Quotient.exact hv) hg

variable {I : Type} {U : I → Set X}

omit [TopologicalSpace R] in
include D in
/-- Translate each section meeting the base component on some sheet, so that
the section itself lies in that component. Empty and inaccessible charts cause no condition. -/
private theorem normalize_sections (b : E) (u : ∀ i, U i → E)
    (hu : ∀ i, Continuous (u i)) (hp : ∀ i z, f (u i z) = z.val)
    (hpath : ∀ i, (U i).Nonempty → PathConnectedSpace (U i)) :
    ∃ v : ∀ i, U i → E, (∀ i, Continuous (v i)) ∧ (∀ i z, f (v i z) = z.val) ∧
      ∀ i z g, Joined b (a g (v i z)) → Joined b (v i z) := by
  classical
  have aux (i : I) : ∃ d, ∀ z g, Joined b (a g (a d (u i z))) → Joined b (a d (u i z)) := by
    by_cases h : ∃ d z, Joined b (a d (u i z))
    · obtain ⟨d,z,hz⟩ := h
      have := hpath i ⟨_,z.property⟩
      exact ⟨d, fun y _ _ => hz.trans ((PathConnectedSpace.joined z y).map
        ((D.cont d).comp (hu i)))⟩
    · exact ⟨1, fun z g hz => (h ⟨g * 1, z, by rw [D.mul]; exact hz⟩).elim⟩
  choose d hd using aux
  exact ⟨fun i z => a (d i) (u i z), fun i => (D.cont _).comp (hu i),
    fun i z => (D.proj _ _).trans (hp i z), hd⟩

omit [TopologicalSpace R] in
/-- On a finite good cover, path lifting and connectedness of the lifted path
component force every loop label to be a product of finitely many overlaps.
Intersect the *generating set* with the actual image before taking closure. -/
theorem pathGroup_fg_of_sections [Finite I] (hf : IsCoveringMap f) (b : E)
    (ho : ∀ i, IsOpen (U i)) (hU : ∀ x, ∃ i, x ∈ U i)
    (hpath : ∀ i, (U i).Nonempty → PathConnectedSpace (U i))
    (hpre : ∀ i j, IsPreconnected (U i ∩ U j))
    (u : ∀ i, U i → E) (hu : ∀ i, Continuous (u i)) (hp : ∀ i z, f (u i z) = z.val) :
    (D.pathGroup b).FG := by
  classical
  obtain ⟨v, hv, hvp, hn⟩ := D.normalize_sections b u hu hp hpath
  obtain ⟨t, ht⟩ := ret_local_transitions f hf U hpre v hv hvp a D.cont D.proj D.fibre
  have label (i : I) (z : U i) (g : G) (h : Joined b (a g (v i z))) : g ∈ D.pathGroup b :=
    h.trans ((hn i z g h).symm.map (D.cont g))
  have full (x : E) : ∃ (i : I) (z : U i) (g : G), a g (v i z) = x := by
    obtain ⟨i,hi⟩ := hU (f x)
    exact ⟨i, ⟨_,hi⟩, D.fibre _ x (hvp i ⟨_,hi⟩)⟩
  obtain ⟨i₀, z₀, d, hd⟩ := full b
  let S := insert d (range (fun p : I × I => t p.1 p.2)) ∩ (D.pathGroup b : Set G)
  let K := Subgroup.closure S
  have hS : S.Finite := ((finite_range _).insert _).subset inter_subset_left
  have hK : K ≤ D.pathGroup b := (Subgroup.closure_le _).mpr inter_subset_right
  have hdK : d ∈ K := Subgroup.subset_closure ⟨mem_insert _ _,
    label i₀ z₀ d (by rw [hd])⟩
  refine (Subgroup.fg_iff _).mpr ⟨S, le_antisymm hK ?_, hS⟩
  intro w hw
  by_contra hwK
  have hwd : w * d ∉ K := fun h => hwK (by simpa using K.mul_mem h (K.inv_mem hdK))
  let W (P : G → Prop) : Set E := {x | ∃ (i : I) (z : U i) (g : G), P g ∧ a g (v i z) = x}
  have op (P : G → Prop) : IsOpen (W P) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨i,z,g,hg,rfl⟩
    have he : f ∘ (a g ∘ v i) = Subtype.val := funext fun y => (D.proj _ _).trans (hvp i y)
    have hemb : IsOpenEmbedding (f ∘ (a g ∘ v i)) := by
      rw [he]
      exact (ho i).isOpenEmbedding_subtypeVal
    have hopen := (hf.isLocalHomeomorph.isOpenEmbedding_of_comp hemb
      ((D.cont g).comp (hv i))).isOpen_range
    apply Filter.mem_of_superset (hopen.mem_nhds (mem_range_self z))
    rintro y ⟨u,rfl⟩
    exact ⟨i,u,g,hg,rfl⟩
  have cover : pathComponent b ⊆ W (· ∈ K) ∪ W (· ∉ K) := by
    intro x _
    obtain ⟨i,z,g,hg⟩ := full x
    by_cases hg' : g ∈ K
    · exact Or.inl ⟨i,z,g,hg',hg⟩
    · exact Or.inr ⟨i,z,g,hg',hg⟩
  have hconn : IsPreconnected (pathComponent b) := isPathConnected_pathComponent.isConnected.2
  obtain ⟨x,hx,⟨i,z,g,hg,hxg⟩,⟨j,y,k,hk,hxk⟩⟩ := hconn _ _ (op _) (op _) cover
    ⟨b, Joined.refl _, i₀,z₀,d,hdK,hd⟩
    ⟨a w b, hw, i₀,z₀,w*d,hwd, by rw [D.mul,hd]⟩
  have hk' := label j y k (by rw [hxk]; exact hx)
  have eq : z.val = y.val := by
    rw [← hvp i z, ← hvp j y, ← D.proj g (v i z), ← D.proj k (v j y), hxg, hxk]
  have ht' : a (t j i) (v j y) = v i z := by
    have hz : y.val ∈ U i := eq ▸ z.property
    exact (ht j i _ y.property hz).trans (congrArg (v i) (Subtype.ext eq.symm))
  have he : g * t j i = k := D.free (v j y) (by
    change a (g * t j i) (v j y) = a k (v j y)
    rw [D.mul, ht', hxg, hxk])
  have hm : t j i ∈ D.pathGroup b := by
    rw [← he] at hk'
    simpa using (D.pathGroup b).mul_mem ((D.pathGroup b).inv_mem (hK hg)) hk'
  exact hk (he ▸ K.mul_mem hg (Subgroup.subset_closure ⟨Or.inr ⟨(j,i),rfl⟩,hm⟩))

end Deck

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Geo

/-- Finiteness of the actual path components follows from the finite good cover,
including for an empty scheme. -/
theorem ret_finite_components (Y : SchFT ℂ) : Finite (ZerothHomotopy Y.ratPt) := by
  obtain ⟨n,U,hU,hc,_⟩ := ret_good_cover Y
  let J := {i : Fin n // (U i).Nonempty}
  let z (i : J) : U i.val := ⟨i.property.choose, i.property.choose_spec⟩
  apply Finite.of_surjective (fun i : J => ZerothHomotopy.mk (z i).val)
  intro c
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨i,hi⟩ := hU.cover x
  let j : J := ⟨i,x,hi⟩
  have := hc i ⟨x,hi⟩
  exact ⟨j,ZerothHomotopy.sound ((PathConnectedSpace.joined (z j) ⟨x,hi⟩).map
    continuous_subtype_val).somePath⟩

namespace Deck
variable {Y T : SchFT ℂ} {p : E → Y.ratPt} (D : Deck p a)

/-- The semialgebraic cover supplies local finite generation, independently
of finite generation of the ambient deck group. -/
theorem ret_pathGroup_fg (hf : IsCoveringMap p) (hsurj : Function.Surjective p) (b : E) :
    (D.pathGroup b).FG := by
  have := ret_ratPt_locallyPathConnected Y
  obtain ⟨n,U,hU,hc,hpre⟩ := ret_good_cover Y
  obtain ⟨u,hu,hp⟩ := ret_local_sections p hf hsurj U hU.isOpen
    (fun i hi => by have := hc i hi; infer_instance)
  refine D.pathGroup_fg_of_sections hf b hU.isOpen hU.cover
    (fun i hi => by have := hc i hi; infer_instance) ?_ u hu hp
  intro i j
  by_cases h : (U i ∩ U j).Nonempty
  · have := hpre i j h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

/-- Specialization to RET. The only arrow inputs are a continuous source,
continuity on the fibre product and fibrewise equivariance. -/
theorem ret_loopGroup_fg {src : T.ratPt → Y.ratPt} {act : T.ratPt → E → E}
    (he : Equivariant p a src act) (hf : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hs : Continuous src)
    (ha : Continuous (fun z : {u : T.ratPt × E // p u.2 = src u.1} => act z.val.1 z.val.2))
    (b : E) : (D.loopGroup he b).FG := by
  have := ret_finite_components Y
  have := ret_finite_components T
  exact D.loopGroup_fg he hf (slides_of_continuous hf hs ha) b
    (fun v _ => D.ret_pathGroup_fg hf hsurj v)

end Deck

/-- In the actual bundle coordinates the resulting finitely generated subgroup
has precisely the indicated carrier. No local generators, words, geometric
component bounds, unit or composition witnesses are required. -/
theorem ret_bundle_image {I : Type} [TopologicalSpace G] [DiscreteTopology G]
    {Y T : SchFT ℂ} (Z : FiberBundleCore I Y.ratPt G) (tr : I → I → Y.ratPt → G)
    (htr : ∀ i j x v, Z.coordChange i j x v = tr i j x * v)
    (src tgt : T ⟶ Y) (c : I → I → T.ratPt → G)
    (hc : ∀ i j, ContinuousOn (c i j) (src.pt ⁻¹' Z.baseSet i ∩ tgt.pt ⁻¹' Z.baseSet j))
    (hchange : ∀ i j i' j' r, src.pt r ∈ Z.baseSet i → tgt.pt r ∈ Z.baseSet j →
      src.pt r ∈ Z.baseSet i' → tgt.pt r ∈ Z.baseSet j' →
      c i' j' r * tr i i' (src.pt r) = tr j j' (tgt.pt r) * c i j r)
    (b : Z.TotalSpace) :
    ∃ H : Subgroup G, Group.FG H ∧
      (∀ g, g ∈ H ↔ Route Z.proj src.pt (retBundleArrow Z src.pt tgt.pt c) b (retDeck Z g b)) ∧
      ∀ g, g ∈ H ↔ Route Z.proj src.pt (retBundleArrow Z src.pt tgt.pt c) b
        ⟨b.1, (show G from b.2) * g⟩ := by
  obtain ⟨hf, hsurj, ha, ho, hinj, htrans, h1, hm⟩ := ret_bundle_discrete Z
    (fun i j x v g => by rw [htr,htr,mul_assoc])
  let D : Deck Z.proj (retDeck Z) := ⟨ha,ho,hinj,htrans,h1,hm⟩
  have he : Equivariant Z.proj (retDeck Z) src.pt (retBundleArrow Z src.pt tgt.pt c) :=
    fun r g z _ => ret_bundle_arrow_deck Z src.pt tgt.pt c r g z
  refine ⟨D.loopGroup he b, (Group.fg_iff_subgroup_fg _).mpr ?_, D.mem_loopGroup_iff he b, ?_⟩
  case refine_2 =>
    intro g
    have h := D.mem_loopGroup_iff he b g⁻¹
    unfold retDeck at h
    rw [inv_inv] at h
    exact (Subgroup.inv_mem_iff _).symm.trans h
  apply D.ret_loopGroup_fg (Y := Y) (T := T) he hf hsurj (src.hom.continuous_an src.over)
  exact ret_bundle_arrow_continuous_map
    (Y := {u : T.ratPt × Z.TotalSpace // Z.proj u.2 = src.pt u.1})
    Z tr htr src.pt tgt.pt c (src.hom.continuous_an src.over)
    (tgt.hom.continuous_an tgt.over) hc hchange (fun u => u.val.1) (fun u => u.val.2)
    continuous_subtype_val.fst continuous_subtype_val.snd (fun u => u.property)

#print axioms Deck.mem_pathGroup_iff
#print axioms Deck.pathGroup_conjugate
#print axioms slides_of_continuous
#print axioms Anchors.difference
#print axioms Anchors.word_iff
#print axioms Deck.transport_words
#print axioms Deck.loopGroup_fg_of_components
#print axioms Deck.pathGroup_fg_of_sections
#print axioms ret_finite_components
#print axioms Deck.ret_loopGroup_fg
#print axioms ret_bundle_image

end Positive.PathGeneration
