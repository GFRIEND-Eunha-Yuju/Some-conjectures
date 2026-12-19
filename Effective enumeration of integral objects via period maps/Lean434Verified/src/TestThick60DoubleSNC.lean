import TestThick60DoublePrime

/-! # Iteration on SNC strata

The inductive datum is the collection of all rank-one maps indexed by the
remaining labels. On the branch which restricts, the class is on the actual
closed stratum, and all remaining maps and the SNC structure descend to it.
No irreducibility of an intersection or of its remaining labels is required. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.Twist58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section Flag
variable {X Y Z : Scheme.{0}} {ι : Type} {B : ι → X.IdealSheafData} {π : X ⟶ Sp ℂ}
    {N : ModSh.{0,0,0} X.𝒪} {M : ι → ModSh.{0,0,0} X.𝒪}
    {f : ∀ l, (M l).Hom N}

/-- One step, retaining the SNC family and its actual arrows for the restriction
branch. The map to the next stratum can be any model of the indicated ideal. -/
theorem snc_label_step (snc : π.SNC B) (hf : ∀ l, LabelMap (B l) (f l))
    (k : ι) (j : Y ⟶ X) [IsClosedImmersion j] (hj : j.ker = B k)
    (q : ℤ) (a : N.H q) (ha : a ≠ 0) :
    ShortExact (f k) (j.map𝒪.unitMod N).transpose ∧
    ((∃ b : (M k).H q, b ≠ 0 ∧ (f k).H q b = a) ∨
      ((j.map𝒪.unitMod N).H q a ≠ 0 ∧
        (j ≫ π).SNC (fun l : {l // l ≠ k} ↦ (B l.val).comap j) ∧
        ∀ l : {l // l ≠ k}, LabelMap ((B l.val).comap j) (j.map𝒪.pullHom (f l.val)))) := by
  refine ⟨(hf k).shortExact j hj (snc.isCartier k), ?_⟩
  exact ((hf k).dichotomy j hj (snc.isCartier k) q a ha).imp_right fun h ↦
    ⟨h,snc.stratum_one k hj,fun l ↦ (hf l.val).pull j⟩

/-- Direct entry at an arbitrary stratum, with any number of labels already
cut. A component is never silently selected from a disconnected intersection. -/
theorem snc_stratum_step (snc : π.SNC B) (s : Set ι) (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = ⨆ k : s, B k.val) (l : ι) (hl : l ∉ s)
    {P : ModSh.{0,0,0} X.𝒪} {u : P.Hom N} (hu : LabelMap (B l) u)
    (j : Z ⟶ Y) [IsClosedImmersion j] (hj : j.ker = (B l).comap i)
    (q : ℤ) (a : (i.map𝒪.pullMod N).H q) (ha : a ≠ 0) :
    let L := i.map𝒪.pullMod N
    let g := i.map𝒪.pullHom u
    ShortExact g (j.map𝒪.unitMod L).transpose ∧
      ((∃ b : (i.map𝒪.pullMod P).H q, b ≠ 0 ∧ g.H q b = a) ∨ (j.map𝒪.unitMod L).H q a ≠ 0) := by
  have hc := (snc.stratum s hi).isCartier ⟨l,hl⟩
  exact ⟨(hu.pull i).shortExact j hj hc,(hu.pull i).dichotomy j hj hc q a ha⟩

/-- Two successive cuts, expressed on the original index type. -/
theorem snc_two_strata (snc : π.SNC B) {k l : ι} (hl : l ≠ k)
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i.ker = B k)
    (j : Z ⟶ Y) [IsClosedImmersion j] (hj : j.ker = (B l).comap i) :
    Smooth (j ≫ i ≫ π) ∧ (j ≫ i ≫ π).SNC
      (fun m : {m // m ≠ k ∧ m ≠ l} ↦ (B m.val).comap (j ≫ i)) := by
  have h := (snc.stratum_one k hi).stratum_one ⟨l,hl⟩ hj
  refine ⟨h.smooth,?_⟩
  let e : {m // m ≠ k ∧ m ≠ l} → {m : {m // m ≠ k} // m ≠ ⟨l,hl⟩} :=
    fun m ↦ ⟨⟨m.val,m.2.1⟩,fun eq ↦ m.2.2 (congrArg Subtype.val eq)⟩
  have ei : Injective e := fun _ _ eq ↦ Subtype.ext (congrArg (fun x ↦ x.val.val) eq)
  have eq : (fun m : {m // m ≠ k ∧ m ≠ l} ↦ (B m.val).comap (j ≫ i)) =
      (fun m : {m : {m // m ≠ k} // m ≠ ⟨l,hl⟩} ↦ ((B m.val.val).comap i).comap j) ∘ e := by
    funext m
    rw [comap_comp]
    rfl
  rw [eq]
  exact h.restrict ei
end Flag

section Prime
variable {W : ComplexVariety} {ι : Type} {B : ι → W.scheme.IdealSheafData}
    (snc : W.structural.SNC B) (ir : ∀ k, IsIrreducible ((B k).support : Set W.scheme))
include snc ir

/-- Identify the *ideal* of an irreducible SNC label at a divisorial point. -/
theorem prime_label_ideal (E : PrimeDivisor W.scheme) (k : ι) (he : E.1 ∈ (B k).support) :
    centre E.1 = B k := by
  have := snc.reduced_label k
  have : AlgebraicGeometry.IsReduced (centre E.1).subscheme := by unfold centre; infer_instance
  have hg := snc.cartierLabels ir
  rw [← ker_subschemeι (centre E.1)]
  apply ker_eq_label
  rw [range_subschemeι,centre,coe_support_vanishingIdeal]
  change closure ({E.1} : Set W.scheme) = _
  rw [hg.eq_of_mem E.2 he]
  exact hg.generic k

/-- Every prime arrow in an irreducible SNC family satisfies the local
coefficient condition required by the flag lemma. -/
theorem snc_prime_map [Smooth W.structural] (hw : W.IsNormal) (R : WeilDivisor W.scheme)
    (F : PrimeDivisor W.scheme) (l : ι) (hf : F.1 ∈ (B l).support) :
    LabelMap (B l) (inc W hw R (R - Finsupp.single F 1) (drop_le R F)) := by
  rw [← prime_label_ideal snc ir F l hf]
  exact prime_labelMap W hw R F

/-- The actual scheme intersection projection used below, with all unused
labels retained as an SNC family. There is no nonemptiness hypothesis. -/
theorem snc_double_rest (E F : PrimeDivisor W.scheme) (hne : E ≠ F)
    (k l : ι) (he : E.1 ∈ (B k).support) (hf : F.1 ∈ (B l).support)
    {T : Scheme.{0}} (i : T ⟶ W.scheme) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (hi : Set.range i = closure ({E.1} : Set W.scheme)) :
    let j := pullback.fst i (centre F.1).subschemeι
    Smooth (j ≫ i ≫ W.structural) ∧
      (j ≫ i ≫ W.structural).SNC
        (fun m : {m // m ≠ k ∧ m ≠ l} ↦ (B m.val).comap (j ≫ i)) := by
  have hg := snc.cartierLabels ir
  have hl : l ≠ k := by
    rintro rfl
    exact hne (Subtype.ext ((hg.eq_of_mem E.2 he).trans (hg.eq_of_mem F.2 hf).symm))
  have := snc.reduced_label k
  have hker : i.ker = B k := by
    apply ker_eq_label
    rw [hi,hg.eq_of_mem E.2 he]
    exact hg.generic k
  let j := pullback.fst i (centre F.1).subschemeι
  have hj : j.ker = (B l).comap i := by
    rw [ker_fst_of_isClosedImmersion,ker_subschemeι,prime_label_ideal snc ir F l hf]
  exact snc_two_strata snc hl i hker j hj
end Prime

#print axioms snc_label_step
#print axioms snc_stratum_step
#print axioms prime_label_ideal
#print axioms snc_prime_map
#print axioms snc_two_strata
#print axioms snc_double_rest
end Q478.Power60
