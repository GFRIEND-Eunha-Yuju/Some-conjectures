import PathGeneration
import PositiveBoundaryDepth
import PositiveComplexMatrix
import PositiveRETFrameAction
import Q478.BoundaryInertia

/-!
# §4.3. Reduction of the actual image of based transport

The loop group consists of the deck labels of paths and arrows returning to
one base fibre. Take the inverse endpoint label for monodromy, in accordance
with `retDeck`. Apply the matrix reduction theorem once to this group. The
finite quotient acts by left translations and distinguishes the boundary
products even in the presence of relations between the meridians.
-/

noncomputable section
open Q478.Cover Q478.Cover.BoundaryInertia Set Topology
namespace Positive.PathGeneration
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {X E R G : Type} [TopologicalSpace X] [TopologicalSpace E] [Group G]
  {f : E → X} {a : G → E → E} {s t : R → X} {L : R → E → E}

namespace Deck
variable (D : Deck f a) (he : Equivariant f a s L)

/-- The frame monodromy has exactly the ordinary based path image. The inverse
converts mathlib's opposite group for deck transformations to the left action. -/
theorem based_monodromy (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (v : E) :
    ∃ ρ : FundamentalGroup X (f v) →* G, ρ.range = D.pathGroup v ∧
      ∀ γ, a (ρ γ)⁻¹ v = (hf.monodromyPerm (f v) γ ⟨v,rfl⟩).val := by
  let : MulAction G E := { smul := a, one_smul := D.one, mul_smul := D.mul }
  have hq : IsQuotientCoveringMap f G := by
    apply (isQuotientCoveringMap_iff_isCoveringMap_and f G).mpr
    refine ⟨hf, hsurj, ⟨D.cont⟩, { right_cancel' := fun _ _ x p => D.free x p }, ?_⟩
    intro x y
    exact ⟨fun h => D.fibre y x h.symm, by rintro ⟨g,rfl⟩; exact D.proj g y⟩
  let z : f ⁻¹' {f v} := ⟨v,rfl⟩
  let d := hq.fundamentalGroupToMulOpposite z
  let ρ : FundamentalGroup X (f v) →* G :=
    { toFun := fun γ => (d γ).unop⁻¹
      map_one' := by rw [map_one, MulOpposite.unop_one, inv_one]
      map_mul' := by intro γ δ; rw [map_mul, MulOpposite.unop_mul, mul_inv_rev] }
  have endpoint (γ) : a (ρ γ)⁻¹ v = (hf.monodromyPerm (f v) γ z).val := by
    change a (d γ).unop⁻¹⁻¹ v = _
    rw [inv_inv]
    exact hq.unop_fundamentalGroupToMulOpposite_smul
  refine ⟨ρ, ?_, endpoint⟩
  ext g
  constructor
  · rintro ⟨γ,rfl⟩
    apply (D.pathGroup v).inv_mem_iff.mp
    change Joined v (a (ρ γ)⁻¹ v)
    rw [endpoint]
    obtain ⟨p⟩ := hf.liftPathQuotient γ.toPath z
    exact ⟨p⟩
  · intro hg
    obtain ⟨p,hp⟩ := (D.mem_pathGroup_iff hf v g⁻¹).mp ((D.pathGroup v).inv_mem hg)
    let γ := FundamentalGroup.fromPath (.mk p)
    refine ⟨γ, inv_injective (D.free v ((endpoint γ).trans ?_))⟩
    exact hp

/-- One connecting chain puts the whole fundamental group at a boundary point
in the same based group. This also supplies the endpoint formula for each meridian. -/
theorem close_monodromy (hf : IsCoveringMap f) (hsurj : Function.Surjective f)
    {b v : E} (h : Route f s L b v) :
    ∃ ρ : FundamentalGroup X (f v) →* D.loopGroup he b,
      ∀ γ, a (ρ γ).val⁻¹ v = (hf.monodromyPerm (f v) γ ⟨v,rfl⟩).val := by
  obtain ⟨ρ,hr,hρ⟩ := D.based_monodromy hf hsurj v
  have hmem (γ) : ρ γ ∈ D.loopGroup he b := by
    have hp : ρ γ ∈ D.pathGroup v := hr ▸ (show ρ γ ∈ ρ.range from ⟨γ,rfl⟩)
    exact (h.trans (.path hp)).trans (D.translate he h.symm (ρ γ))
  exact ⟨ρ.codRestrict _ hmem, hρ⟩

/-- Finite generation of one fundamental group per reachable component suffices. -/
theorem loopGroup_fg_of_pi1 [LocallyPathConnectedSpace X] [TopologicalSpace R]
    [LocallyPathConnectedSpace R] [Finite (ConnectedComponents X)] [Finite (ConnectedComponents R)]
    (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (hs : Slides f s L) (b : E)
    (hπ : ∀ i : Objects f s L b, ∃ x, ZerothHomotopy.mk x = i.val ∧
      Group.FG (FundamentalGroup X x)) : (D.loopGroup he b).FG := by
  apply D.loopGroup_fg_of_components he hf hs b
  intro i
  obtain ⟨x,hx,hfg⟩ := hπ i
  obtain ⟨v,rfl⟩ := hsurj x
  obtain ⟨ρ,hr,_⟩ := D.based_monodromy hf hsurj v
  exact ⟨v,hx,hr ▸ (Group.fg_iff_subgroup_fg ρ.range).mp inferInstance⟩

end Deck

section Reduction
variable {C K N : Type} {k : C → ℕ} [Field K] [Fintype N] [DecidableEq N]

/-- The one quotient can also distinguish distinct elements of an arbitrary
finite test set, even after the same change of path, on every sheet. -/
structure BoundaryReduction (T : (c : C) → Fin (k c) → G) (m : ℕ) (S : Set G)
    (q : FiniteImage G) : Prop where
  normal : q.map.ker.Normal
  index : q.map.ker.FiniteIndex
  inertia : PreservesInertia T m q
  separates : SeparatesShortWords T m q
  distinguish : ∀ g : G, ∀ x : q.carrier,
    InjOn (fun w => q.map (g * w * g⁻¹) * x) (insert 1 S)
  stabilizer : ∀ {P : Type} [Group P] (ρ : P →* G) (x : q.carrier),
    {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker

/-- Apply one matrix reduction to the differences of test elements and the
bounded products. The exponent bound retains torsion orders as well. -/
theorem reduce_image [Finite C] (H : Subgroup G) (hH : H.FG)
    (M : G →* (Matrix N N K)ˣ) (hM : Function.Injective M)
    (T : (c : C) → Fin (k c) → H) (m : ℕ) (S : Set H) (hS : S.Finite) :
    ∃ q : FiniteImage H, BoundaryReduction T m S q := by
  classical
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  let F := M.comp H.subtype
  obtain ⟨A,hA,ha⟩ := (Subgroup.fg_iff F.range).mp
    ((Group.fg_iff_subgroup_fg F.range).mp inferInstance)
  have gen (g : H) : F g ∈ Subgroup.closure A := hA.symm ▸ (show F g ∈ F.range from ⟨g,rfl⟩)
  let B := insert 1 S
  have : Finite B := (hS.insert 1).to_subtype
  let W := (Σ c : C, Fin (k c) → Fin m) ⊕ (B × B)
  let w : W → H := Sum.elim (fun p => boundaryWord (T p.1) p.2)
    (fun p => p.1.val * p.2.val⁻¹)
  let : Fintype W := Fintype.ofFinite _
  let d := max (max m 1) (Finset.univ.sup fun i => orderOf (w i)) + 1
  obtain ⟨q,hq,_⟩ := linear_boundary_cover F (hM.comp Subtype.coe_injective) A ha gen
    (fun _ : W => 1) d (fun i _ => w i) (MonoidHom.id _)
  have order (i : W) : InertiaBound q (max m 1) (w i) := by
    have hi := Finset.le_sup (f := fun i => orderOf (w i)) (Finset.mem_univ i)
    apply InertiaBound.of_avoid (M := d) (Nat.lt_succ_of_le (le_max_left _ _))
      (Nat.lt_succ_of_le (hi.trans (le_max_right _ _)))
    intro e he hn heq
    refine hq i (fun _ => ⟨e,he⟩) ?_ 1 1 ?_
    · simpa [boundaryWord, List.ofFn_succ] using hn
    · simpa [boundaryWord, List.ofFn_succ] using heq
  have hI : PreservesInertia T m q := by
    intro c t ht
    have h := order (.inl ⟨c,fun i => ⟨t i,ht i⟩⟩)
    exact ⟨h.1,fun hn => lt_of_le_of_lt (le_max_left _ _) (h.2 hn)⟩
  refine ⟨q, inferInstance, inferInstance, hI, hI.separates, ?_,
    fun ρ x => restricted_stabilizer q.map ρ x⟩
  intro g x u hu v hv huv
  have h := (order (.inr (⟨u,hu⟩,⟨v,hv⟩))).fixed_iff (e := 1) (Or.inl (le_max_right _ _)) g x
  change q.map (g * (u * v⁻¹) ^ 1 * g⁻¹) * x = x ↔ (u * v⁻¹) ^ 1 = 1 at h
  rw [pow_one, mul_inv_eq_one] at h
  apply h.mp
  rw [show g * (u * v⁻¹) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹)⁻¹ by group,
    map_mul, map_inv, mul_eq_right, mul_inv_eq_one]
  exact mul_right_cancel huv

namespace Deck
variable (D : Deck f a) (he : Equivariant f a s L) [TopologicalSpace R]

/-- The §4.3 quotient for prescribed boundary words in the actual transport group.
The sliding condition follows from continuity on composable pairs. -/
theorem path_quotient [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace R]
    [Finite (ConnectedComponents X)] [Finite (ConnectedComponents R)] [Finite C]
    (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (hs : Continuous s)
    (hc : Continuous (fun z : {p : R × E // f p.2 = s p.1} => L z.val.1 z.val.2)) (b : E)
    (hπ : ∀ i : Objects f s L b, ∃ x, ZerothHomotopy.mk x = i.val ∧
      Group.FG (FundamentalGroup X x))
    (M : G →* (Matrix N N K)ˣ) (hM : Function.Injective M)
    (T : (c : C) → Fin (k c) → D.loopGroup he b) (m : ℕ)
    (S : Set (D.loopGroup he b)) (hS : S.Finite) :
    ∃ q : FiniteImage (D.loopGroup he b), BoundaryReduction T m S q :=
  reduce_image _ (D.loopGroup_fg_of_pi1 he hf hsurj (slides_of_continuous hf hs hc) b hπ)
    M hM T m S hS

end Deck
end Reduction

namespace Deck
variable (D : Deck f a) (he : Equivariant f a s L)

include D he in
/-- In a saturated connected component every point admits a reachable frame.
The backwards direction for arrows uses transitivity on the target fibre. -/
theorem reachable_over [LocallyPathConnectedSpace X] (hf : IsCoveringMap f)
    (hsurj : Function.Surjective f) (hL : ∀ r x, f x = s r → f (L r x) = t r)
    (hsat : ∀ V : Set X, IsClopen V → (∀ r, s r ∈ V ↔ t r ∈ V) → V.Nonempty → V = univ)
    (b : E) (x : X) : ∃ v, f v = x ∧ Route f s L b v := by
  let V : Set X := {x | ∃ v, f v = x ∧ Route f s L b v}
  have along {y z : X} (p : Joined y z) (hy : y ∈ V) : z ∈ V := by
    obtain ⟨v,rfl,hv⟩ := hy
    obtain ⟨p⟩ := p
    obtain ⟨w,hw,hw0⟩ := hf.exists_path_lifts p.toContinuousMap v p.source
    exact ⟨w 1,(congrFun hw 1).trans p.target,hv.trans (.path ⟨⟨w,hw0,rfl⟩⟩)⟩
  have hcl : IsClopen V := by
    refine ⟨?_,isOpen_iff_mem_nhds.mpr ?_⟩
    swap
    · intro y hy
      exact Filter.mem_of_superset ((IsOpen.pathComponent y).mem_nhds (mem_pathComponent_self y))
        fun _ h => along h hy
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro y hy
      exact Filter.mem_of_superset ((IsOpen.pathComponent y).mem_nhds (mem_pathComponent_self y))
        fun z (h : Joined y z) hz => hy (along h.symm hz)
  have har (r : R) : s r ∈ V ↔ t r ∈ V := by
    constructor
    · rintro ⟨v,hv,p⟩
      exact ⟨_,hL r v hv,p.trans (.arrow r v hv)⟩
    · rintro ⟨v,hv,p⟩
      obtain ⟨u,hu⟩ := hsurj (s r)
      obtain ⟨g,hg⟩ := D.fibre (L r u) v ((hL r u hu).trans hv.symm)
      have hs := (D.proj g u).trans hu
      have e := (he r g u hu).trans hg
      exact ⟨_,hs,p.trans ((show Route f s L (a g u) v from e ▸ Route.arrow r _ hs).symm)⟩
  have hV := hsat V hcl har ⟨f b,b,rfl,.path (.refl b)⟩
  exact show x ∈ V from hV.symm ▸ mem_univ x

omit [TopologicalSpace X] in
/-- The difference between any two reachable frames in one fibre is a unique
based loop label. This is the change-of-chain element. -/
theorem difference_unique {b v w : E} (hv : Route f s L b v) (hw : Route f s L b w)
    (h : f v = f w) : ∃! g : D.loopGroup he b, a g v = w := by
  obtain ⟨g,hg⟩ := D.fibre v w h
  have p : Route f s L b (a g v) := hg.symm ▸ hw
  refine ⟨⟨g,p.trans (D.translate he hv.symm g)⟩,hg,?_⟩
  exact fun _ e => Subtype.ext (D.free v (e.trans hg.symm))

/-- Changing the connecting chain conjugates the full homomorphism by one
based loop, simultaneously for every meridian or other loop at the point. -/
theorem change_chain (hf : IsCoveringMap f) {b : E} {x : X} (v w : f ⁻¹' {x})
    (hv : Route f s L b v.val) (hw : Route f s L b w.val)
    (ρ τ : FundamentalGroup X x →* D.loopGroup he b)
    (hρ : ∀ γ, a (ρ γ).val⁻¹ v.val = (hf.monodromyPerm x γ v).val)
    (hτ : ∀ γ, a (τ γ).val⁻¹ w.val = (hf.monodromyPerm x γ w).val) :
    ∃ g : D.loopGroup he b, a g.val v.val = w.val ∧ ∀ γ, τ γ = g * ρ γ * g⁻¹ := by
  obtain ⟨g,hg⟩ := (D.difference_unique he hv hw (v.property.trans w.property.symm)).exists
  have commute (γ : Path.Homotopic.Quotient x x) :
      a g.val (hf.monodromy γ v).val = (hf.monodromy γ w).val := by
    obtain ⟨p⟩ := γ
    let u := hf.liftPath p.toContinuousMap v.val (p.source.trans v.property.symm)
    have e : (a g.val) ∘ u = hf.liftPath p.toContinuousMap w.val (p.source.trans w.property.symm) := by
      apply (hf.eq_liftPath_iff _).mpr
      refine ⟨(D.cont _).comp u.continuous,funext fun t => (D.proj _ _).trans ?_,?_⟩
      · exact congrFun (hf.liftPath_lifts ..) t
      · exact (congrArg (a g.val) (hf.liftPath_zero ..)).trans hg
    exact congrFun e 1
  refine ⟨g,hg,fun γ => ?_⟩
  have h : (τ γ)⁻¹ * g = g * (ρ γ)⁻¹ := by
    apply Subtype.ext
    apply D.free v.val
    dsimp only
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
      D.mul,D.mul,hg,hτ,hρ]
    exact (commute γ.toPath).symm
  have e := congrArg Inv.inv (eq_mul_inv_of_mul_eq h)
  simpa only [mul_inv_rev,inv_inv,← mul_assoc] using e

/-- A single quotient for geometric loops at any family of reachable points.
The base homomorphisms are computed from actual lifts. -/
theorem meridian_quotient {C K N : Type} [Finite C] {k : C → ℕ} [Field K] [Fintype N]
    [DecidableEq N] (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (b : E)
    (hfg : (D.loopGroup he b).FG) (M : G →* (Matrix N N K)ˣ) (hM : Function.Injective M)
    (x : C → X) (reach : ∀ c, ∃ v, f v = x c ∧ Route f s L b v)
    (γ : (c : C) → Fin (k c) → FundamentalGroup X (x c))
    (m : ℕ) (S : Set (D.loopGroup he b)) (hS : S.Finite) :
    ∃ ρ : (c : C) → FundamentalGroup X (x c) →* D.loopGroup he b,
      (∀ c, ∃ v : f ⁻¹' {x c}, Route f s L b v.val ∧
        ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val) ∧
      ∃ q : FiniteImage (D.loopGroup he b), BoundaryReduction (fun c i => ρ c (γ c i)) m S q := by
  have label (y : X) (h : ∃ v, f v = y ∧ Route f s L b v) :
      ∃ ρ : FundamentalGroup X y →* D.loopGroup he b,
      ∃ v : f ⁻¹' {y}, Route f s L b v.val ∧
        ∀ δ, a (ρ δ).val⁻¹ v.val = (hf.monodromyPerm y δ v).val := by
    obtain ⟨v,rfl,hv⟩ := h
    obtain ⟨ρ,hρ⟩ := D.close_monodromy he hf hsurj hv
    exact ⟨ρ,⟨v,rfl⟩,hv,hρ⟩
  choose ρ hρ using fun c => label (x c) (reach c)
  exact ⟨ρ,hρ,reduce_image _ hfg M hM (fun c i => ρ c (γ c i)) m S hS⟩

variable {I : Type} {U : I → Set X}

/-- Choose parallel local sections through reachable frames. Every transition
and arrow coordinate then belongs to the exact based loop image. -/
theorem reachable_coords [LocallyPathConnectedSpace X] (hf : IsCoveringMap f)
    (hsurj : Function.Surjective f) (hL : ∀ r x, f x = s r → f (L r x) = t r)
    (hsat : ∀ V : Set X, IsClopen V → (∀ r, s r ∈ V ↔ t r ∈ V) → V.Nonempty → V = univ)
    (b : E) (ho : ∀ i, IsOpen (U i))
    (hsc : ∀ i, (U i).Nonempty → SimplyConnectedSpace (U i)) :
    ∃ u : ∀ i, U i → E, (∀ i, Continuous (u i)) ∧ (∀ i x, f (u i x) = x.val) ∧
      (∀ i x, Route f s L b (u i x)) ∧ Nonempty (RetFrameCoord U u s t a L (D.loopGroup he b)) := by
  classical
  obtain ⟨v,hv,hp⟩ := ret_local_sections f hf hsurj U ho hsc
  have aux (i : I) : ∃ d : G, ∀ x, Route f s L b (a d (v i x)) := by
    by_cases hi : (U i).Nonempty
    · have := hsc i hi
      let x : U i := ⟨hi.choose,hi.choose_spec⟩
      obtain ⟨y,hy,hr⟩ := D.reachable_over he hf hsurj hL hsat b x.val
      obtain ⟨d,hd⟩ := D.fibre (v i x) y ((hp i x).trans hy.symm)
      have h : Route f s L b (a d (v i x)) := hd.symm ▸ hr
      exact ⟨d,fun z => h.trans (.path ((PathConnectedSpace.joined x z).map
        ((D.cont d).comp (hv i))))⟩
    · exact ⟨1,fun x => (hi ⟨x.val,x.property⟩).elim⟩
  choose d hd using aux
  let u (i : I) (x : U i) := a (d i) (v i x)
  have hu (i : I) (x : U i) : f (u i x) = x.val := (D.proj _ _).trans (hp i x)
  have tr (i j : I) (x : X) : ∃ g : D.loopGroup he b, ∀ hi hj,
      a g (u i ⟨x,hi⟩) = u j ⟨x,hj⟩ := by
    by_cases h : x ∈ U i ∧ x ∈ U j
    · obtain ⟨g,hg⟩ := (D.difference_unique he (hd i ⟨x,h.1⟩) (hd j ⟨x,h.2⟩)
        ((hu i ⟨x,h.1⟩).trans (hu j ⟨x,h.2⟩).symm)).exists
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨1,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  have ar (i j : I) (r : R) : ∃ g : D.loopGroup he b, ∀ hi hj,
      a g (L r (u i ⟨s r,hi⟩)) = u j ⟨t r,hj⟩ := by
    by_cases h : s r ∈ U i ∧ t r ∈ U j
    · have hs := hu i ⟨s r,h.1⟩
      have p := (hd i ⟨s r,h.1⟩).trans (.arrow r _ hs)
      obtain ⟨g,hg⟩ := (D.difference_unique he p (hd j ⟨t r,h.2⟩)
        ((hL r _ hs).trans (hu j ⟨t r,h.2⟩).symm)).exists
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨1,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose c hc using tr
  choose l hl using ar
  exact ⟨u,fun i => (D.cont _).comp (hv i),hu,hd,⟨⟨c,l,hc,hl⟩⟩⟩

end Deck

section Sheets

variable {B : Type} [TopologicalSpace B] {π : B → X} {l : R → B → B} {H : Subgroup G}
  {q : FiniteImage H} {b : E}

/-- The sheet with coordinate `y` relative to a reachable frame. Changing the
closing chain acts by left translation. Moving the frame along a lifted arrow
keeps the coordinate constant, just as lifting a path does. -/
structure SheetFrame (f : E → X) (s : R → X) (a : G → E → E) (L : R → E → E)
    (b : E) {H : Subgroup G} (q : FiniteImage H) (π : B → X) (l : R → B → B) where
  send : {v // Route f s L b v} → q.carrier → B
  proj : ∀ v y, π (send v y) = f v.val
  unique : ∀ (v : {v // Route f s L b v}) z, π z = f v.val → ∃! y, send v y = z
  along : ∀ y, Continuous (fun v => send v y)
  relabel : ∀ (v w : {v // Route f s L b v}) (g : H), a g.val⁻¹ v.val = w.val → ∀ y, send w y = send v (q.map g * y)
  arrow : ∀ r (v w : {v // Route f s L b v}), f v.val = s r → L r v.val = w.val → ∀ y, l r (send v y) = send w y

/-- Transfer the original reachable frames to the finite bundle and along the
comparison homeomorphism. The default chart need not vary continuously. -/
theorem Deck.sheet_frame (D : Deck f a) (he : Equivariant f a s L)
    [TopologicalSpace G] [DiscreteTopology G] (hf : IsCoveringMap f)
    {I : Type} {U : I → Set X} {u : ∀ i, U i → E}
    (F : RetFrameCoord U u s t a L (D.loopGroup he b))
    (hu : ∀ i, Continuous (u i)) (hp : ∀ i x, f (u i x) = x.val)
    (hr : ∀ i x, Route f s L b (u i x)) (hL : ∀ r x, f x = s r → f (L r x) = t r)
    (q : FiniteImage (D.loopGroup he b)) [TopologicalSpace q.carrier]
    (Z : FiberBundleCore I X q.carrier) (hZ : Z.baseSet = U)
    (hcoord : ∀ i j x v, Z.coordChange i j x v = q.map (F.tr i j x) * v)
    (d : Z.TotalSpace ≃ₜ B) (hd : ∀ z, π (d z) = Z.proj z) :
    Nonempty (SheetFrame f s a L b q π (fun r z => d (retBundleArrow Z s t
      (fun i j r => q.map (F.ar i j r)) r (d.symm z)))) := by
  subst U
  let W := {v // Route f s L b v}
  let p : W → X := fun v => f v.val
  have cp : Continuous p := hf.continuous.comp continuous_subtype_val
  have diff (i : I) (v : W) (h : p v ∈ Z.baseSet i) :=
    (D.difference_unique he v.property (hr i ⟨p v,h⟩) (hp i ⟨p v,h⟩).symm).exists
  choose k hk using diff
  let k₀ (v : W) := k (Z.indexAt (p v)) v (Z.mem_baseSet_at _)
  let σ (v : W) (y : q.carrier) : Z.TotalSpace := ⟨p v,q.map (k₀ v) * y⟩
  let u₀ (x : X) := u (Z.indexAt x) ⟨x,Z.mem_baseSet_at _⟩
  have hk₀ (v : W) : a (k₀ v) v.val = u₀ (p v) := hk _ _ _
  refine ⟨⟨fun v y => d (σ v y),fun v y => hd _,?_,?_,?_,?_⟩⟩
  · intro v z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := d.surjective z
    rw [hd] at hz
    change x = p v at hz
    subst x
    refine ⟨(q.map (k₀ v))⁻¹ * (show q.carrier from y),?_,?_⟩
    · exact congrArg (fun w : q.carrier => d ⟨p v,w⟩)
        (mul_inv_cancel_left (q.map (k₀ v)) (show q.carrier from y))
    · intro w e
      exact (eq_inv_mul_iff_mul_eq).mpr (congrArg
        (fun z : Z.TotalSpace => (show q.carrier from z.2)) (d.injective e))
  · intro y
    apply d.continuous.comp
    refine ret_bundle_chart_continuous Z (fun v => σ v y) cp ?_
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let V := ↥(p ⁻¹' Z.baseSet i)
    let j (v : V) : Z.baseSet i := ⟨p v.val,v.property⟩
    have cj : Continuous j := (cp.comp continuous_subtype_val).subtype_mk _
    have ck : Continuous (fun v : V => k i v.val v.property) :=
      ret_transition_continuous f hf (fun v : V => v.val.val) (fun v => u i (j v))
        (continuous_subtype_val.comp continuous_subtype_val) ((hu i).comp cj)
        (fun g : D.loopGroup he b => a g) (fun g => D.cont g) (fun g => D.proj g)
        (fun x _ _ h => Subtype.ext (D.free x h)) _ (fun v => hk i v.val v.property)
    have c : Continuous (fun g : D.loopGroup he b => q.map g * y) := continuous_of_discreteTopology
    apply (c.comp ck).congr
    intro v
    have e : F.tr (Z.indexAt (p v.val)) i (p v.val) * k₀ v.val = k i v.val v.property := by
      apply Subtype.ext
      apply D.free v.val.val
      dsimp only
      rw [Subgroup.coe_mul,D.mul,hk₀,hk]
      exact F.tr_eq _ _ _ (Z.mem_baseSet_at _) v.property
    change q.map (k i v.val v.property) * y =
      Z.coordChange (Z.indexAt (p v.val)) i (p v.val) (q.map (k₀ v.val) * y)
    rw [hcoord,← mul_assoc,← map_mul,e]
  · intro v w g h y
    have e : p w = p v := (congrArg f h.symm).trans (D.proj _ _)
    have eq : k₀ w = k₀ v * g := by
      apply Subtype.ext
      apply D.free w.val
      dsimp only
      rw [hk₀,e,Subgroup.coe_mul,D.mul,← h,← D.mul g.val,mul_inv_cancel,D.one,hk₀]
    unfold σ
    rw [eq,map_mul,mul_assoc,e]
  · intro r v w h hw y
    have e : p w = t r := (congrArg f hw.symm).trans (hL r _ h)
    have eq : F.ar (Z.indexAt (s r)) (Z.indexAt (t r)) r * k₀ v = k₀ w := by
      apply Subtype.ext
      apply D.free w.val
      dsimp only
      change p v = s r at h
      rw [hk₀,e,Subgroup.coe_mul,D.mul,← hw,← he r _ _ h,hk₀,h]
      exact F.ar_eq _ _ _ (Z.mem_baseSet_at _) (Z.mem_baseSet_at _)
    rw [d.symm_apply_apply]
    unfold retBundleArrow σ
    dsimp only
    rw [← mul_assoc,← map_mul,eq,e]

namespace SheetFrame
variable (F : SheetFrame f s a L b q π l)

private theorem from_zero (t : unitInterval) : Joined 0 t :=
  ⟨⟨⟨fun r => r * t,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩⟩

omit [TopologicalSpace X] in
/-- A chain from a reachable frame lifts on every sheet, including backwards
steps. The coordinate relative to the moving frame is unchanged. -/
theorem route {v w : E} (h : Route f s L v w) (hv : Route f s L b v) (y : q.carrier) :
    Route π s l (F.send ⟨v,hv⟩ y) (F.send ⟨w,hv.trans h⟩ y) := by
  induction h with
  | @path v w h =>
    obtain ⟨p⟩ := h
    have hr (t : unitInterval) : Route f s L b (p t) := by
      have j := (from_zero t).map p.continuous
      rw [p.source] at j
      exact hv.trans (.path j)
    let e (t : unitInterval) : {v // Route f s L b v} := ⟨p t,hr t⟩
    have h₀ : e 0 = ⟨v,hv⟩ := Subtype.ext p.source
    have h₁ : e 1 = ⟨w,hv.trans (.path ⟨p⟩)⟩ := Subtype.ext p.target
    rw [← h₀,← h₁]
    exact .path ((from_zero 1).map ((F.along y).comp
      (show Continuous e from p.continuous.subtype_mk _)))
  | arrow r v h =>
    rw [← F.arrow r ⟨v,hv⟩ ⟨L r v,hv.trans (.arrow r v h)⟩ h rfl]
    exact .arrow r _ ((F.proj _ _).trans h)
  | symm h ih => exact (ih (hv.trans h.symm)).symm
  | trans h _ ih ik => exact (ih hv).trans (ik (hv.trans h))

/-- Coordinates are a bijection, without a transitivity assumption on the
restricted monodromy of this particular object component. -/
def fiberEquiv {x : X} (v : f ⁻¹' {x}) (hv : Route f s L b v.val) :
    q.carrier ≃ (π ⁻¹' {x}) :=
  Equiv.ofBijective (fun y => ⟨F.send ⟨v.val,hv⟩ y,(F.proj _ _).trans v.property⟩) (by
    constructor
    · intro y z e
      exact (F.unique ⟨v.val,hv⟩ _ (F.proj _ y)).unique rfl (congrArg Subtype.val e.symm)
    · intro z
      obtain ⟨y,hy⟩ := (F.unique ⟨v.val,hv⟩ z.val (z.property.trans v.property.symm)).exists
      exact ⟨y,Subtype.ext hy⟩)

/-- The finite cover acts by the computed left translation for the *actual*
lift of any loop. The only endpoint to compute is in the original frame cover. -/
theorem monodromy (hf : IsCoveringMap f) (hπ : IsCoveringMap π) {x : X}
    (v : f ⁻¹' {x}) (hv : Route f s L b v.val) (γ : Path.Homotopic.Quotient x x)
    (g : H) (hg : a g.val⁻¹ v.val = (hf.monodromy γ v).val) (y : q.carrier) :
    hπ.monodromy γ (F.fiberEquiv v hv y) = F.fiberEquiv v hv (q.map g * y) := by
  obtain ⟨p⟩ := γ
  let z := F.fiberEquiv v hv y
  let w := hf.liftPath p.toContinuousMap v.val (p.source.trans v.property.symm)
  have hw : w 0 = v.val := hf.liftPath_zero ..
  have hr (t : unitInterval) : Route f s L b (w t) := by
    have j := (from_zero t).map w.continuous
    rw [hw] at j
    exact hv.trans (.path j)
  let e (t : unitInterval) : {v // Route f s L b v} := ⟨w t,hr t⟩
  let u : C(unitInterval,B) := ⟨fun t => F.send (e t) y,
    (F.along y).comp (show Continuous e from w.continuous.subtype_mk _)⟩
  have e₀ : e 0 = ⟨v.val,hv⟩ := Subtype.ext hw
  have hlift : u = hπ.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm) := by
    apply (hπ.eq_liftPath_iff' _).mpr
    exact ⟨funext fun t => (F.proj (e t) y).trans (congrFun (hf.liftPath_lifts _ _ _) t),
      congrArg (fun w => F.send w y) e₀⟩
  apply Subtype.ext
  change hπ.liftPath p.toContinuousMap z.val (p.source.trans z.property.symm) 1 = _
  rw [← hlift]
  exact F.relabel ⟨v.val,hv⟩ (e 1) g hg y

include F in
/-- The stabilizer of every geometric sheet equals the kernel of the same
restricted homomorphism. -/
theorem closed_iff (hf : IsCoveringMap f) (hπ : IsCoveringMap π) {x : X}
    (v : f ⁻¹' {x}) (hv : Route f s L b v.val) (ρ : FundamentalGroup X x →* H)
    (hρ : ∀ γ, a (ρ γ).val⁻¹ v.val = (hf.monodromyPerm x γ v).val)
    (γ : FundamentalGroup X x) (z : π ⁻¹' {x}) :
    ClosedLift hπ γ z ↔ γ ∈ (q.map.comp ρ).ker := by
  obtain ⟨y,rfl⟩ := (F.fiberEquiv v hv).surjective z
  rw [closedLift_iff]
  change hπ.monodromy γ.toPath _ = _ ↔ q.map (ρ γ) = 1
  rw [F.monodromy hf hπ v hv _ _ (hρ γ), (F.fiberEquiv v hv).injective.eq_iff,mul_eq_right]

omit [TopologicalSpace X] in
include F in
/-- The single finite quotient is transitive for chains, even when the
restriction to ordinary paths on one atlas component has many orbits. -/
theorem transitive (D : Deck f a) (he : Equivariant f a s L) (hH : H = D.loopGroup he b)
    (reach : ∀ x, ∃ v, f v = x ∧ Route f s L b v) (z z' : B) : Route π s l z z' := by
  subst H
  let v₀ : {v // Route f s L b v} := ⟨b,.path (.refl b)⟩
  have all (w : B) : Route π s l (F.send v₀ 1) w := by
    obtain ⟨v,hv,h⟩ := reach (π w)
    obtain ⟨y,rfl⟩ := (F.unique ⟨v,h⟩ w hv.symm).exists
    obtain ⟨g,rfl⟩ := q.onto y
    have hg : Route f s L b (a g.val⁻¹ b) := (D.loopGroup he b).inv_mem g.property
    have h₁ := F.route hg v₀.property 1
    rw [F.relabel v₀ ⟨_,v₀.property.trans hg⟩ g rfl,mul_one] at h₁
    exact h₁.trans (F.route h v₀.property (q.map g))
  exact (all z).symm.trans (all z')

end SheetFrame

/-- Boundary returns on the geometric cover, without supplied lifts of the
individual meridians in the finite model. -/
theorem BoundaryReduction.closed_word {C : Type} {k : C → ℕ} {m : ℕ} {S : Set H}
    {x : C → X} {γ : (c : C) → Fin (k c) → FundamentalGroup X (x c)}
    {ρ : (c : C) → FundamentalGroup X (x c) →* H}
    (red : BoundaryReduction (fun c i => ρ c (γ c i)) m S q)
    (F : SheetFrame f s a L b q π l) (hf : IsCoveringMap f) (hπ : IsCoveringMap π)
    (c : C) (v : f ⁻¹' {x c}) (hv : Route f s L b v.val)
    (hρ : ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val)
    (t : Fin (k c) → ℕ) (ht : ∀ i, t i < m) (e : ℕ)
    (he : e ≤ m ∨ IsOfFinOrder (ρ c (word (γ c) t))) (z : π ⁻¹' {x c}) :
    ClosedLift hπ (word (γ c) t ^ e) z ↔ ρ c (word (γ c) t ^ e) = 1 := by
  rw [F.closed_iff hf hπ v hv (ρ c) hρ]
  change q.map (ρ c (word (γ c) t ^ e)) = 1 ↔ _
  rw [map_pow,map_word]
  rw [map_word] at he
  simpa only [one_mul,inv_one,mul_one] using (red.inertia c t ht).fixed_iff he 1 1

/-- For the tested words a loop closes on a finite sheet exactly when it
closes at the original frame. No finite-cover endpoint is an input. -/
theorem BoundaryReduction.reflects_lift {C : Type} {k : C → ℕ} {m : ℕ} {S : Set H}
    {x : C → X} {γ : (c : C) → Fin (k c) → FundamentalGroup X (x c)}
    {ρ : (c : C) → FundamentalGroup X (x c) →* H}
    (red : BoundaryReduction (fun c i => ρ c (γ c i)) m S q) (D : Deck f a)
    (F : SheetFrame f s a L b q π l) (hf : IsCoveringMap f) (hπ : IsCoveringMap π)
    (c : C) (v : f ⁻¹' {x c}) (hv : Route f s L b v.val)
    (hρ : ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val)
    (t : Fin (k c) → ℕ) (ht : ∀ i, t i < m) (e : ℕ)
    (he : e ≤ m ∨ IsOfFinOrder (ρ c (word (γ c) t))) (z : π ⁻¹' {x c}) :
    ClosedLift hπ (word (γ c) t ^ e) z ↔ ClosedLift hf (word (γ c) t ^ e) v := by
  rw [red.closed_word F hf hπ c v hv hρ t ht e he z,closedLift_iff]
  constructor
  · intro h
    apply Subtype.ext
    rw [← hρ,h,Subgroup.coe_one,inv_one,D.one]
  · intro h
    apply Subtype.ext
    apply inv_injective
    apply D.free v.val
    dsimp only
    rw [hρ,h,Subgroup.coe_one,inv_one,D.one]

end Sheets

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Geo

section RET
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500

variable {Y A : SchFT ℂ} {src tgt : A ⟶ Y} {p : E → Y.ratPt} {act : A.ratPt → E → E}
  (D : Deck p a) (he : Equivariant p a src.pt act)

/-- The algebraic model has the prescribed quotient transitions. An algebraic
family of arrows acts on the model by the prescribed quotient matrices. -/
def RetModel (src tgt : A ⟶ Y) (p : E → Y.ratPt) (a : G → E → E) (act : A.ratPt → E → E)
    (b : E) {H : Subgroup G} (q : FiniteImage H) [TopologicalSpace q.carrier] : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set Y.ratPt) (u : ∀ i, U i → E)
    (F : RetFrameCoord U u src.pt tgt.pt a act H)
    (Z : FiberBundleCore (Fin n) Y.ratPt q.carrier) (V : SchFT ℂ) (π : V ⟶ Y)
    (d : Z.TotalSpace ≃ₜ V.ratPt),
    SA.GoodCover Set.univ U ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, p (u i x) = x.val) ∧
    (∀ i x, Route p src.pt act b (u i x)) ∧ Z.baseSet = U ∧
    (∀ i j x v, Z.coordChange i j x v = q.map (F.tr i j x) * v) ∧
    IsFinite π.hom ∧ Etale π.hom ∧ Surjective π.hom ∧ (∀ z, π.pt (d z) = Z.proj z) ∧
    IsCoveringMap (π.pt : V.ratPt → Y.ratPt) ∧ Nonempty (SheetFrame p src.pt a act b q π.pt
      (fun r z => d (retBundleArrow Z src.pt tgt.pt (fun i j r => q.map (F.ar i j r)) r (d.symm z)))) ∧
    (∀ z w, Route (π.pt : V.ratPt → Y.ratPt) src.pt
      (fun r z => d (retBundleArrow Z src.pt tgt.pt (fun i j r => q.map (F.ar i j r)) r (d.symm z))) z w) ∧
    Continuous (fun w : {w : A.ratPt × Z.TotalSpace // src.pt w.1 = Z.proj w.2} =>
      retBundleArrow Z src.pt tgt.pt (fun i j r => q.map (F.ar i j r)) w.val.1 w.val.2) ∧
    ∀ (P : SchFT ℂ) (r : P ⟶ A) (l : P ⟶ V), l ≫ π = r ≫ src →
      ∃ h : P ⟶ V, h ≫ π = r ≫ tgt ∧ ∀ x : P.ratPt,
        h.pt x = d (retBundleArrow Z src.pt tgt.pt (fun i j y => q.map (F.ar i j y))
          (r.pt x) (d.symm (l.pt x)))

/-- Realize any finite quotient of the exact based subgroup using `ret_quotient_model`.
No generation hypothesis on the group of a given system of chart coordinates is needed. -/
theorem Deck.ret_model_of_image [IsAffine Y.X] [TopologicalSpace G] [DiscreteTopology G]
    (hn : ∀ x : Y.X, IsDomain (Y.X.Os x) ∧ IsIntegrallyClosed (Y.X.Os x))
    (hf : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hL : ∀ r x, p x = src.pt r → p (act r x) = tgt.pt r)
    (hc : Continuous (fun z : {w : A.ratPt × E // p w.2 = src.pt w.1} => act z.val.1 z.val.2))
    (hsat : ∀ V : Set Y.ratPt, IsClopen V → (∀ r, src.pt r ∈ V ↔ tgt.pt r ∈ V) →
      V.Nonempty → V = univ) (b : E) (q : FiniteImage (D.loopGroup he b))
    [TopologicalSpace q.carrier] [DiscreteTopology q.carrier] :
    RetModel src tgt p a act b q := by
  have : IsQuasiProjective Y.π := IsQuasiProjective.of_affine Y.π
  have := ret_ratPt_locallyPathConnected Y
  obtain ⟨n,U,hU,hsc,_⟩ := ret_good_cover Y
  obtain ⟨u,hu,hp,hr,⟨F⟩⟩ := D.reachable_coords he hf hsurj hL hsat b hU.isOpen
    (fun i hi => by have := hsc i hi; infer_instance)
  have htr := F.tr_continuous D.free p hf hu D.cont D.proj
  have har := F.ar_continuous D.free p hf hu D.cont D.proj (src.continuous_pt _)
    (tgt.continuous_pt _) (fun r x h₁ h₂ h => hc.comp ((h₁.prodMk h₂).subtype_mk h)) hp
  have hact (r g i) (hi : src.pt r ∈ U i) := he r g _ (hp i ⟨src.pt r,hi⟩)
  obtain ⟨Z,V,π,d,hZ,hcoord,hfin,het,hs,hd⟩ :=
    ret_quotient_model hn F hU D.free D.one D.mul htr q.map
  have hcov : IsCoveringMap (π.pt : V.ratPt → Y.ratPt) := by
    apply (IsCoveringMap.comp_homeomorph_iff d).mp
    rw [show π.pt ∘ d = Z.proj from funext hd]
    exact FiberBundle.isCoveringMap (F := q.carrier) (E := Z.Fiber)
  obtain ⟨W⟩ := D.sheet_frame he hf F hu hp hr hL q Z hZ hcoord d hd
  refine ⟨n,U,u,F,Z,V,π,d,hU,hu,hp,hr,hZ,hcoord,hfin,het,hs,hd,hcov,⟨W⟩,
    W.transitive D he rfl (D.reachable_over he hf hsurj hL hsat b),?_,?_⟩
  · apply ret_bundle_arrow_continuous Z (fun i j x => q.map (F.tr i j x)) hcoord
      src.pt tgt.pt _ (src.continuous_pt _) (tgt.continuous_pt _)
    · rw [hZ]
      exact fun i j => (show Continuous q.map from continuous_of_discreteTopology).comp_continuousOn
        (har i j)
    · rw [hZ]
      intro i j i' j' r hi hj hi' hj'
      rw [← map_mul,← map_mul,F.ar_change D.free D.mul hact i j i' j' r hi hj hi' hj']
  · exact fun _ r l hl => ret_frame_action F D.free D.mul hact har q.map Z hZ hcoord π d hd r l hl

/-- The RET version of §4.3 for a finite-dimensional real local system. The
boundary input consists of actual loops in the atlas at arbitrary chart points.
A connecting chain and its homomorphism are constructed for each point. All
charts, all tests and the algebraic model use the same surjective finite image. -/
theorem Deck.ret_boundary_model [IsAffine Y.X]
    {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]
    {a : (M ≃ₗ[ℝ] M) → E → E} (D : Deck p a) (he : Equivariant p a src.pt act)
    (hn : ∀ x : Y.X, IsDomain (Y.X.Os x) ∧ IsIntegrallyClosed (Y.X.Os x))
    (hf : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hL : ∀ r x, p x = src.pt r → p (act r x) = tgt.pt r)
    (hc : Continuous (fun z : {w : A.ratPt × E // p w.2 = src.pt w.1} => act z.val.1 z.val.2))
    (hsat : ∀ V : Set Y.ratPt, IsClopen V → (∀ r, src.pt r ∈ V ↔ tgt.pt r ∈ V) →
      V.Nonempty → V = univ) (b : E)
    {C : Type} [Finite C] {k : C → ℕ} (x : C → Y.ratPt)
    (γ : (c : C) → Fin (k c) → FundamentalGroup Y.ratPt (x c))
    (m : ℕ) (S : Set (D.loopGroup he b)) (hS : S.Finite) :
    ∃ ρ : (c : C) → FundamentalGroup Y.ratPt (x c) →* D.loopGroup he b,
      (∀ c, ∃ v : p ⁻¹' {x c}, Route p src.pt act b v.val ∧
        ∀ δ, a (ρ c δ).val⁻¹ v.val = (hf.monodromyPerm (x c) δ v).val) ∧
      ∃ q : FiniteImage (D.loopGroup he b), BoundaryReduction (fun c i => ρ c (γ c i)) m S q ∧
        ∀ [TopologicalSpace q.carrier] [DiscreteTopology q.carrier], RetModel src tgt p a act b q := by
  have := ret_ratPt_locallyPathConnected Y
  have hfg := D.ret_loopGroup_fg (T := A) he hf hsurj (src.continuous_pt _) hc b
  obtain ⟨ρ,hρ,q,hq⟩ := D.meridian_quotient he hf hsurj b hfg (complexMatrix M)
    (complexMatrix_injective M) x (fun c => D.reachable_over he hf hsurj hL hsat b (x c)) γ m S hS
  refine ⟨ρ,hρ,q,hq,?_⟩
  intro _ _
  exact D.ret_model_of_image he hn hf hsurj hL hc hsat b q

end RET

#print axioms Deck.based_monodromy
#print axioms Deck.close_monodromy
#print axioms Deck.loopGroup_fg_of_pi1
#print axioms reduce_image
#print axioms Deck.path_quotient
#print axioms Deck.reachable_over
#print axioms Deck.difference_unique
#print axioms Deck.change_chain
#print axioms Deck.meridian_quotient
#print axioms Deck.reachable_coords
#print axioms Deck.sheet_frame
#print axioms SheetFrame.route
#print axioms SheetFrame.fiberEquiv
#print axioms SheetFrame.monodromy
#print axioms SheetFrame.closed_iff
#print axioms SheetFrame.transitive
#print axioms BoundaryReduction.closed_word
#print axioms BoundaryReduction.reflects_lift
#print axioms Deck.ret_model_of_image
#print axioms Deck.ret_boundary_model

end Positive.PathGeneration
end
