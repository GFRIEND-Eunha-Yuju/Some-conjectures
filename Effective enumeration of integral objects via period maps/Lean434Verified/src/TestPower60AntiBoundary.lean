import TestPower60AntiStratum
import TestFraction60Branch

/-! # The fractional boundary section on an actual routed intersection

Decompose the zero ideal on W at the generic points of its prime labels,
then pull back the ideal and the section together. The inverse images need
not be irreducible or even nonempty. Their SNC hypothesis makes the product
Cartier on the intersection, without a flatness assumption on the immersion. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section Section
variable {X Z : Scheme.{0}} {B : WeilDivisor X} {m : ℕ} {i : Z ⟶ X} {N : Z.Line} {s : Z.Raw}

/-- The weighted product, including labels whose inverse image is empty. -/
abbrev fractionalIdeal (B : WeilDivisor X) (i : Z ⟶ X) : Z.IdealSheafData :=
  ∏ G : ↥B.support, ((centre G.val.1).comap i) ^ (B G.val).toNat

/-- A section of the given line, with its scheme-theoretic zero ideal. -/
structure BoundarySection (B : WeilDivisor X) (m : ℕ) (i : Z ⟶ X) (N : Z.Line) (s : Z.Raw) : Prop where
  degrees : ∀ G : ↥B.support, 0 < (B G.val).toNat ∧ (B G.val).toNat < m
  reg : N.Reg s
  cartier : (fractionalIdeal B i).IsCartier
  stalk : ∀ x, (fractionalIdeal B i).stalk x = Ideal.span {s x}

lemma BoundarySection.regular (h : BoundarySection B m i N s) (x : Z) : s x ∈ (Z.Os x)⁰ :=
  (h.cartier.principal x).of_le_span (h.stalk x).le

/-- This also treats empty support and a point missing all the labels. -/
theorem BoundarySection.unit_iff (h : BoundarySection B m i N s) (x : Z) :
    IsUnit (s x) ↔ ∀ G : ↥B.support, x ∉ ((centre G.val.1).comap i).support := by
  have eq (G : ↥B.support) : (((centre G.val.1).comap i) ^ (B G.val).toNat).support =
      ((centre G.val.1).comap i).support := support_pow _ _ (h.degrees G).1.ne'
  rw [← Ideal.span_singleton_eq_top,← h.stalk,← not_ne_iff,← mem_support_iff_stalk_ne_top,
    fractionalIdeal,mem_support_prod]
  simp only [Finset.mem_univ,true_and,eq,not_exists]

/-- Any choice of local equations gives the actual coefficient up to a unit,
with exactly the original exponents. No cancellation in a domain is needed. -/
theorem BoundarySection.local_eq (h : BoundarySection B m i N s) (x : Z)
    (t : ↥B.support → Z.Os x)
    (ht : ∀ G, ((centre G.val.1).comap i).stalk x = Ideal.span {t G}) :
    ∃ u : (Z.Os x)ˣ, s x = u.val * ∏ G : ↥B.support, t G ^ (B G.val).toNat := by
  have e : (fractionalIdeal B i).stalk x =
      Ideal.span {∏ G : ↥B.support, t G ^ (B G.val).toNat} := by
    rw [fractionalIdeal,stalk_prod,← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun G _ ↦ by rw [stalk_pow,ht,Ideal.span_singleton_pow]
  obtain ⟨u,hu,he⟩ := exists_unit_of_span_eq ((h.cartier.principal x).of_le_span e.le)
    (e.symm.trans (h.stalk x))
  exact ⟨hu.unit,he.symm⟩
end Section

variable {W : ComplexVariety} {hw : W.IsNormal} {R K C J B L : WeilDivisor W.scheme}
    {m : ℕ} {T H D U A I : W.scheme.Line} {Z : Scheme.{0}} {i : Z ⟶ W.scheme}
    {q : ℤ} {a : (i.map𝒪.pullMod (divMod W hw R)).H q}

/-- In the fixed frame the rational function 1 is regular as a section of
I. Its cut is the product with the full multiplicities on W, not a radical. -/
theorem boundary_cut (hw : W.IsNormal) {k : Frames W} (model : Models W B k I)
    (eff : ∀ E, 0 ≤ B E) (snc : W.structural.SNC (centres B.support)) :
    ∃ s : W.scheme.Raw, I.Reg s ∧ (∀ z, value k s z = 1) ∧
      Cut W B s (∏ G : ↥B.support, centre G.val.1 ^ (B G.val).toNat) := by
  have ord1 (E : PrimeDivisor W.scheme) : W.scheme.ord (1 : W.scheme.functionFieldˣ).val E.1 = 0 := by
    have e := ord_pow W.scheme (1 : W.scheme.functionField) one_ne_zero 0 E.1
    simp only [pow_zero,Nat.cast_zero,zero_mul] at e
    exact e
  obtain ⟨s,reg,val,_⟩ := model.section_of_ord hw 1 (fun E ↦ by rw [ord1,zero_add]; exact eff E)
  obtain ⟨N,cut⟩ := model.cut reg 1 val
  have p1 : principalDivisor W.scheme 1 = 0 := by
    ext E
    rw [principalDivisor_apply,ord1,Finsupp.zero_apply]
  rw [p1,zero_add] at cut
  have gen (G : ↥B.support) : IsGenericPoint G.val.1 ((centre G.val.1).support : Set W.scheme) := by
    rw [Principal58.centre,coe_support_vanishingIdeal]
    exact isGenericPoint_closure
  have off (E : PrimeDivisor W.scheme) (ho : ∀ G : ↥B.support, E.1 ∉ (centre G.val.1).support) :
      B E = 0 := Finsupp.notMem_support_iff.mp fun he ↦ ho ⟨E,he⟩ (gen ⟨E,he⟩).mem
  have eq := cut.snc_product snc (fun G ↦ (gen G).isIrreducible) off (e := Subtype.val) gen
  exact ⟨s,reg,val,eq ▸ cut⟩

/-- The actual comap of a weighted cut. Cartierness is obtained on the
source of `i` from its own SNC equations, not by assuming `i` flat. -/
theorem boundary_of_cut {s : W.scheme.Raw} (reg : I.Reg s)
    (cut : Cut W B s (∏ G : ↥B.support, centre G.val.1 ^ (B G.val).toNat))
    (frac : ∀ G, 0 ≤ B G ∧ B G < (m : ℤ))
    (snc : (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i)) :
    BoundarySection B m i (i.lineMap I) (i.rawMap s) := by
  refine ⟨?_,reg.pull i,?_,?_⟩
  · intro G
    have ne := Finsupp.mem_support_iff.mp G.property
    have hb := frac G.val
    omega
  · unfold fractionalIdeal
    exact isCartier_prod fun G _ ↦ (snc.isCartier G).pow (B G.val).toNat
  · intro x
    have eq : fractionalIdeal B i = (∏ G : ↥B.support, centre G.val.1 ^ (B G.val).toNat).comap i := by
      simp only [fractionalIdeal,comap_prod,comap_pow]
    rw [eq,stalk_comap,cut.stalk,Ideal.map_span,Set.image_singleton]
    rfl

/-- Retain the very same ambient root, section and raw pullback. Do not
assume that a closed immersion preserves arbitrary effective Cartier cuts. -/
theorem AmpleRestriction.boundary_pull (geo : AmpleRestriction W hw R K C B L m T H D U A I i q a)
    (frac : ∀ G, 0 ≤ B G ∧ B G < (m : ℤ))
    (allS : W.structural.SNC (centres (J.support ∪ B.support)))
    (snc : (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i)) :
    ∃ (f g k : Frames W) (s : W.scheme.Raw), Root W (R-C) K B L m f g k U A I ∧
      I.Reg s ∧ (∀ z, value k s z = 1) ∧
      Cut W B s (∏ G : ↥B.support, centre G.val.1 ^ (B G.val).toNat) ∧
      BoundarySection B m i (i.lineMap I) (i.rawMap s) := by
  let e : ↥B.support → ↥(J.support ∪ B.support) := fun G ↦ ⟨G.val,Finset.mem_union_right _ G.property⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : ↥(J.support ∪ B.support) ↦ x.val) h)
  have sb : W.structural.SNC (centres B.support) := allS.restrict (e := e) he
  obtain ⟨f,g,k,r⟩ := geo.ambient.root
  obtain ⟨s,reg,val,cut⟩ := boundary_cut hw r.fixed (fun E ↦ (frac E).1) sb
  exact ⟨f,g,k,s,r,reg,val,cut,boundary_of_cut reg cut frac snc⟩

/-- Endpoint interface: pass `wall.frac`, the joint SNC from the packet,
and the residual SNC from that very endpoint. -/
theorem AmpleRestriction.boundary_section (geo : AmpleRestriction W hw R K C B L m T H D U A I i q a)
    (frac : ∀ G, 0 ≤ B G ∧ B G < (m : ℤ))
    (allS : W.structural.SNC (centres (J.support ∪ B.support)))
    (snc : (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i)) :
    ∃ s : Z.Raw, BoundarySection B m i (i.lineMap I) s := by
  obtain ⟨_,_,_,s,_,_,_,_,hs⟩ := geo.boundary_pull (J := J) frac allS snc
  exact ⟨i.rawMap s,hs⟩

#check AmpleRestriction.boundary_section
#check AmpleRestriction.boundary_pull
#check BoundarySection.stalk
#check BoundarySection.degrees
#check BoundarySection.local_eq
#print axioms fractionalIdeal
#print axioms BoundarySection
#print axioms BoundarySection.regular
#print axioms BoundarySection.unit_iff
#print axioms BoundarySection.local_eq
#print axioms boundary_cut
#print axioms boundary_of_cut
#print axioms AmpleRestriction.boundary_pull
#print axioms AmpleRestriction.boundary_section
end Q478.Power60
