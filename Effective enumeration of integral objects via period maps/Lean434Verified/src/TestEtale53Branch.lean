import SixKltFibre

/-! # Identifying the descended finite covering with a specified intermediate space

The quotient by connected components is canonical. If the composite factors
through a connected-fibre quotient followed by a map with discrete fibres,
that very map is a finite covering, and the original square is cartesian in
spaces. No separation or local contractibility of the two base spaces is needed.
-/
noncomputable section
open Set Topology Filter Q478.Res Q478.Res.Glue
open OAI.NumberTheory.Transcendence.Curves
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Etale53
open private Leaf push leafTopology push_surjective same_leaf descend_cover from SixFibreStep
attribute [local instance] leafTopology

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B] {p : Y → X} {q : A → Y} {u : A → B} {r : B → X}

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem branch_eq (hu : IsQuotientMap u) (hc : ∀ b, IsConnected (u ⁻¹' {b}))
    (hr : ∀ x, IsDiscrete (r ⁻¹' {x})) (w : ∀ a, r (u a) = p (q a)) (a b : A) :
    push p q a = push p q b ↔ u a = u b := by
  constructor
  · intro e
    let T := connectedComponentIn ((p ∘ q) ⁻¹' {p (q a)}) a
    have ha : a ∈ T := mem_connectedComponentIn rfl
    have hb : b ∈ T := by
      change b ∈ Leaf.part (push p q a)
      rw [e]
      exact mem_connectedComponentIn rfl
    have sub : u '' T ⊆ r ⁻¹' {p (q a)} := by
      rintro _ ⟨z,hz,rfl⟩
      exact (w z).trans (connectedComponentIn_subset ((p ∘ q) ⁻¹' {p (q a)}) a hz)
    have con : IsPreconnected (u '' T) :=
      isPreconnected_connectedComponentIn.image u hu.continuous.continuousOn
    exact con.isDiscrete_iff_subsingleton.mp ((hr _).mono sub)
      (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  · intro h
    have sub : u ⁻¹' {u a} ⊆ (p ∘ q) ⁻¹' {p (q a)} := by
      intro z hz
      exact (w z).symm.trans ((congrArg r (show u z = u a from hz)).trans (w a))
    have eq := connectedComponentIn_eq
      ((hc (u a)).isPreconnected.subset_connectedComponentIn (show a ∈ u ⁻¹' {u a} from rfl)
        sub (show b ∈ u ⁻¹' {u a} from h.symm))
    have e : p (q b) = p (q a) := sub h.symm
    simp only [push,e,eq]

/-- The canonical comparison to a fibre product is open, even when the base
is not Hausdorff: isolate the second coordinate in a single sheet. -/
private theorem open_pair (hq : IsOpenMap q) (cu : Continuous u) (hr : IsCoveringMap r)
    (w : ∀ a, r (u a) = p (q a)) :
    IsOpenMap (fun a ↦ (⟨(q a,u a),w a⟩ : {v : Y × B // r v.2 = p v.1})) := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨U,ho,hu,hi⟩ := hr.isLocalHomeomorph.isLocallyInjective (u a)
  let V := q '' (S ∩ u ⁻¹' U)
  have ov : IsOpen V := hq _ (hS.inter (ho.preimage cu))
  refine mem_of_superset (((ov.prod ho).preimage continuous_subtype_val).mem_nhds
    (show (q a,u a) ∈ V ×ˢ U from ⟨⟨a,⟨ha,hu⟩,rfl⟩,hu⟩)) ?_
  rintro ⟨⟨y,b⟩,h⟩ ⟨⟨z,⟨hz,hzu⟩,hy⟩,hb⟩
  exact ⟨z,hz,Subtype.ext (Prod.ext hy (hi hzu hb
    ((w z).trans ((congrArg p hy).trans h.symm))))⟩

/-- A discrete factor with connected-fibre quotient is the actual finite
cover downstairs. In particular the comparison is onto every compatible
pair, not just injective on one marked detector fibre. -/
theorem descend_intermediate (hp : IsQuotientMap p) (hc : ∀ x, IsConnected (p ⁻¹' {x}))
    (hs : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ T : Set Y,
      IsOpen T ∧ IsConnected T ∧ p ⁻¹' V ⊆ T ∧ SplitsCovers T)
    (hq : FinCovering q) (hu : IsQuotientMap u) (conn : ∀ b, IsConnected (u ⁻¹' {b}))
    (hr : ∀ x, IsDiscrete (r ⁻¹' {x})) (w : ∀ a, r (u a) = p (q a)) :
    FinCovering r ∧ IsHomeomorph
      (fun a ↦ (⟨(q a,u a),w a⟩ : {v : Y × B // r v.2 = p v.1})) := by
  have eq := branch_eq hu conn hr w
  obtain ⟨cov,sep⟩ := descend_cover hp hc hs hq.covering
  choose s es using hu.surjective
  let d : B → Leaf p q := push p q ∘ s
  have com : d ∘ u = push p q := funext fun a ↦ (eq _ _).mpr (es _)
  have quotient : IsQuotientMap (push p q) := ⟨⟨rfl⟩, push_surjective p q⟩
  have home : IsHomeomorph d := by
    apply isHomeomorph_iff_isQuotientMap_injective.mpr
    refine ⟨hu.of_comp_isQuotientMap (com.symm ▸ quotient),?_⟩
    intro b c e
    exact (es b).symm.trans (((eq _ _).mp e).trans (es c))
  have cr : IsCoveringMap r := by
    have h : (Leaf.base : Leaf p q → X) ∘ home.homeomorph d = r :=
      funext fun b ↦ (w (s b)).symm.trans (congrArg r (es b))
    rw [← h]
    exact cov.comp_homeomorph _
  have fill (y : Y) (b : B) (h : r b = p y) : ∃ z, q z = y ∧ u z = b := by
    obtain ⟨a,rfl⟩ := hu.surjective b
    obtain ⟨V,_,hx,T,_,_,sub,split⟩ := hs (p (q a))
    have e := (w a).symm.trans h
    let t : T := ⟨q a,sub hx⟩
    let t' : T := ⟨y,sub (show p y ∈ V by rwa [← e])⟩
    obtain ⟨L,ha,hL⟩ := split hq.covering t a rfl
    have he := same_leaf hc L hL t t' e ((preimage_mono (singleton_subset_iff.mpr hx)).trans sub)
    rw [ha] at he
    exact ⟨L t',hL t',(eq _ _).mp he.symm⟩
  refine ⟨⟨cr,?_⟩,(hq.covering.continuous.prodMk hu.continuous).subtype_mk _,
    open_pair hq.covering.isOpenMap hu.continuous cr w,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hp.surjective x
    refine ((hq.finite_fiber y).image u).subset ?_
    intro b hb
    obtain ⟨z,hz,he⟩ := fill y b hb
    exact ⟨z,hz,he⟩
  · intro a b h
    have e : (q a,u a) = (q b,u b) := congrArg Subtype.val h
    exact sep a b (congrArg Prod.fst e) ((eq a b).mpr (congrArg Prod.snd e))
  · rintro ⟨⟨y,b⟩,h⟩
    obtain ⟨z,hz,he⟩ := fill y b h
    exact ⟨z,Subtype.ext (Prod.ext hz he)⟩

#print axioms descend_intermediate
end Positive.TheoremSix.Etale53
