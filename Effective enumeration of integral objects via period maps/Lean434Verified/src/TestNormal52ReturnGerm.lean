import ArcRestriction
import Mathlib.Topology.Sheaves.EtaleSpace
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-! # Extending a finite covering by germs of lifts

Use the direct image of the sheaf of lifts, not a choice of markings or
transition functions. A loop test on a neighbourhood trivializes its
restriction to the open part. Connected smaller intersections then give
both injectivity and surjectivity onto *every* stalk on that neighbourhood.
The open part is allowed to miss entire components of the base. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace Set Filter Topology
open OAI.NumberTheory.Transcendence.Curves
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6000
namespace Positive.TheoremSix.Isolated.Normal52.Return
variable {N T O A : Type} [TopologicalSpace N] [TopologicalSpace T]
  [TopologicalSpace O] [TopologicalSpace A]

/-- A continuous lift on the actual inverse image, with no value stipulated
at a point of the boundary. -/
abbrev Lifts (j : T → N) (g : T → O) (q : A → O) (U : Opens N) :=
  {s : C(↥(j ⁻¹' (U : Set N)), A) // ∀ t, q (s t) = g t.val}

def lifts (j : T → N) (g : T → O) (q : A → O) : (TopCat.of N).Presheaf (Type) where
  obj U := Lifts j g q U.unop
  map {_U _V} i := ↾fun s ↦
    ⟨⟨fun t ↦ s.val ⟨t.val,i.unop.le t.property⟩,
      s.val.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun t ↦ s.property ⟨t.val,i.unop.le t.property⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Connected punctured neighbourhoods on the support, empty ones elsewhere. -/
def Small (j : T → N) (U : Opens N) : Prop :=
  IsEmpty ↥(j ⁻¹' (U : Set N)) ∨
    (IsConnected (j ⁻¹' (U : Set N)) ∧ (U : Set N) ⊆ closure (range j))

def Basis (j : T → N) : Prop := ∀ (x : N) (W : Opens N), x ∈ W →
  ∃ U : Opens N, x ∈ U ∧ U ≤ W ∧ Small j U

def Returns (j : T → N) {g : T → O} (hg : Continuous g) {q : A → O}
    (hq : IsCoveringMap q) (U : Opens N) : Prop :=
  ∀ {t : T} (p : Path t t), (∀ u, j (p u) ∈ U) →
    ∀ a, hq.monodromy (.mk (p.map hg)) a = a

variable {j : T → N} {g : T → O} {q : A → O} {U V : Opens N}

private theorem unique_lift (hq : IsCoveringMap q) (hc : IsConnected (j ⁻¹' (U : Set N)))
    (s r : Lifts j g q U) (t : ↥(j ⁻¹' (U : Set N))) (h : s.val t = r.val t) : s = r := by
  have := isConnected_iff_connectedSpace.mp hc
  apply Subtype.ext
  apply ContinuousMap.coe_injective
  exact hq.eq_of_comp_eq s.val.continuous r.val.continuous
    (funext fun x ↦ (s.property x).trans (r.property x).symm) t h

private theorem finite_lifts (hq : FinCovering q) (h : Small j U) : Finite (Lifts j g q U) := by
  rcases h with h|⟨hc,_⟩
  · have : Subsingleton (Lifts j g q U) := ⟨fun s r ↦ Subtype.ext (ContinuousMap.ext
      (fun x ↦ isEmptyElim x))⟩
    infer_instance
  obtain ⟨x,hx⟩ := hc.nonempty
  let t : ↥(j ⁻¹' (U : Set N)) := ⟨x,hx⟩
  have : Finite ↥(q ⁻¹' {g x}) := hq.finite_fiber _
  exact Finite.of_injective (fun s : Lifts j g q U ↦ (⟨s.val t,s.property t⟩ : ↥(q ⁻¹' {g x})))
    (fun s r e ↦ unique_lift hq.covering hc s r t (congrArg Subtype.val e))

variable [LocallyPathConnectedSpace T] {hg : Continuous g} {hq : IsCoveringMap q}

/-- The loop hypothesis supplies a lift through any prescribed point of
any fibre, with no connectedness hypothesis on the covering space. -/
theorem lift_through (hj : Continuous j) (h : Small j U) (hr : Returns j hg hq U)
    (t : ↥(j ⁻¹' (U : Set N))) (a : A) (ha : q a = g t.val) :
    ∃ s : Lifts j g q U, s.val t = a := by
  rcases h with h|⟨hc,_⟩
  · exact isEmptyElim t
  have := isConnected_iff_connectedSpace.mp hc
  have := (U.isOpen.preimage hj).locallyPathConnectedSpace
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := ↥(j ⁻¹' (U : Set N)))
  let f : C(↥(j ⁻¹' (U : Set N)), O) := ⟨_,hg.comp continuous_subtype_val⟩
  obtain ⟨s,hs,eq⟩ := (Active.fixed_iff_based_lift (t := t) hq f ⟨a,ha⟩).mp (by
    intro γ
    obtain ⟨p,hp⟩ : ∃ p : Path t t, FundamentalGroup.fromPath (.mk p) = γ :=
      Quotient.exists_rep γ.toPath
    subst γ
    exact hr (p.map continuous_subtype_val) (fun u ↦ (p u).property) ⟨a,ha⟩)
  exact ⟨⟨s,eq⟩,hs⟩

/-- Restriction to a smaller good neighbourhood through the same point
forgets and creates no sheets. -/
private theorem restriction (hj : Continuous j) (hu : Small j U) (hr : Returns j hg hq U)
    (hv : Small j V) (i : V ⟶ U) {x : N} (hx : x ∈ V) :
    Function.Bijective ((lifts j g q).map i.op) := by
  rcases hu with h|⟨hc,hd⟩
  · have h' : IsEmpty ↥(j ⁻¹' (V : Set N)) := ⟨fun t ↦ h.false ⟨t.val,i.le t.property⟩⟩
    refine ⟨fun s r _ ↦ Subtype.ext (ContinuousMap.ext fun t ↦ isEmptyElim t),?_⟩
    intro r
    exact ⟨⟨⟨isEmptyElim,continuous_of_discreteTopology⟩,fun t ↦ isEmptyElim t⟩,
      Subtype.ext (ContinuousMap.ext fun t ↦ isEmptyElim t)⟩
  obtain ⟨_,hy,t,rfl⟩ := mem_closure_iff.mp (hd (i.le hx)) V V.isOpen hx
  let a : ↥(j ⁻¹' (V : Set N)) := ⟨t,hy⟩
  let b : ↥(j ⁻¹' (U : Set N)) := ⟨t,i.le hy⟩
  rcases hv with h|⟨cv,_⟩
  · exact isEmptyElim a
  constructor
  · intro s r he
    exact unique_lift hq hc s r b (congrArg (fun w : Lifts j g q V ↦ w.val a) he)
  · intro r
    change Lifts j g q V at r
    obtain ⟨s,hs⟩ := lift_through hj (.inr ⟨hc,hd⟩) hr b (r.val a) (r.property a)
    exact ⟨s,unique_lift hq cv _ r a hs⟩

/-- Crucially the same neighbourhood works at *all* its points. -/
theorem germs_bijective (hj : Continuous j) (hb : Basis j) (hu : Small j U)
    (hr : Returns j hg hq U) (x : N) (hx : x ∈ U) :
    Function.Bijective ((lifts j g q).germ U x hx) := by
  let F := lifts j g q
  constructor
  · intro s r e
    obtain ⟨W,hw,i,k,h⟩ := F.germ_eq x hx hx s r e
    obtain ⟨V,hv,le,good⟩ := hb x W hw
    let a := homOfLE le
    have h' := congrArg (fun z ↦ F.map a.op z) h
    have : i = k := Subsingleton.elim ..
    subst k
    exact (restriction hj hu hr good (a ≫ i) hv).injective h'
  · intro z
    obtain ⟨W,le,hw,s,hs⟩ := F.exists_le_germ_eq z hx
    obtain ⟨V,hv,l,good⟩ := hb x W hw
    let a := homOfLE l
    let i := homOfLE (l.trans le)
    obtain ⟨r,he⟩ := (restriction hj hu hr good i hv).surjective (F.map a.op s)
    exact ⟨r,(F.germ_res_apply i x hv r).symm.trans
      ((congrArg (fun t ↦ F.germ V x hv t) he).trans ((F.germ_res_apply a x hv s).trans hs))⟩

/-- Direct image of the sheaf of lifts is a genuine finite covering. -/
theorem finite_covering (hj : Continuous j) (hb : Basis j) (hf : FinCovering q)
    (hr : ∀ x : N, ∃ U : Opens N, x ∈ U ∧ Returns j hg hf.covering U) :
    FinCovering (TopCat.Presheaf.EtaleSpace.base (F := lifts j g q)) := by
  let F := lifts j g q
  have local_bij (x : N) : ∃ U : Opens N, x ∈ U ∧ Small j U ∧
      ∀ y (hy : y ∈ U), Function.Bijective (F.germ U y hy) := by
    obtain ⟨W,hw,ret⟩ := hr x
    obtain ⟨U,hu,l,sm⟩ := hb x W hw
    have r : Returns j hg hf.covering U := fun p h ↦ ret p (fun t ↦ l (h t))
    exact ⟨U,hu,sm,germs_bijective hj hb sm r⟩
  refine ⟨TopCat.Presheaf.EtaleSpace.isCoveringMap_base (fun x ↦ ?_),fun x ↦ ?_⟩
  · obtain ⟨U,hu,_,h⟩ := local_bij x
    exact ⟨U,hu,h⟩
  obtain ⟨U,hu,sm,bij⟩ := local_bij x
  have := finite_lifts (g := g) hf sm
  let k (s : Lifts j g q U) : F.EtaleSpace := ⟨x,F.germ U x hu s⟩
  refine (finite_range k).subset ?_
  rintro ⟨y,z⟩ (h : y = x)
  subst y
  obtain ⟨s,rfl⟩ := (bij x hu).surjective z
  exact ⟨s,rfl⟩

#print axioms finite_covering
end Positive.TheoremSix.Isolated.Normal52.Return
