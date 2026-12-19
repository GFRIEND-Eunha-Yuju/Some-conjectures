import TestPower60FieldTracePoleSNC

/-! Pullback followed by multiplication by the given section is split injective
on cohomology. In particular nonvanishing goes forward to the specified line. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
attribute [local instance] fieldModule

variable {X Y : ComplexVariety}

/-- Identify the specified section with 1, not just the two abstract lines. -/
lemma cut_equiv_one (hy : Y.IsNormal) {B : Y.scheme.Line} {s : Y.scheme.Raw}
    (hs : B.Reg s) {A : WeilDivisor Y.scheme} {I : Y.scheme.IdealSheafData}
    (ha : Cut Y A s I) : ∃ e : B.toMod.Equiv (divMod Y hy A),
      ∀ y, e y (s y) = onePole hy A ha.nonneg y := by
  have ne (y) : s y ≠ 0 := nonZeroDivisors.ne_zero
    ((ha.cartier.principal y).of_le_span (ha.stalk y).le)
  obtain ⟨g,hg,val⟩ := models_of_cut hy hs ne ha
  obtain ⟨e,he⟩ := hg.charts.basis hy
  refine ⟨{ stalk := e, good := Sheets.map_of_regAt ?_ }, ?_⟩
  · intro y a h
    change (ratSheaf Y.scheme).RegAt y (fun z => (e z (a z)).val)
    apply (fieldGerms Y.scheme).regAt_modSh.mpr
    change ∀ᶠ z in 𝓝 y, (e z (a z)).val = (e y (a y)).val
    simp only [he]
    exact (hg.regular y a).mp h
  · intro y
    exact Subtype.ext ((he y (s y)).trans (val y))

/-- Tensor the identified section with any line, in the order used by `smulMap`. -/
lemma cut_twist_map (hy : Y.IsNormal) {B : Y.scheme.Line} {s : Y.scheme.Raw}
    (hs : B.Reg s) {A : WeilDivisor Y.scheme} {I : Y.scheme.IdealSheafData}
    (ha : Cut Y A s I) (M : Y.scheme.Line) :
    ∃ v : (B * M).toMod.Hom ((divMod Y hy A).twist M),
      v.comp (M.toMod.smulMap s hs) = lineInclusion (toPole hy A ha.nonneg) M := by
  obtain ⟨e,he⟩ := cut_equiv_one hy hs ha
  let f := fun y => (e y).toLinearMap
  have hf : (B * M).toMod.HomRegOn ((divMod Y hy A).twist M) Set.univ f := by
    intro y _ a h
    have h' : (B.toMod.twist M).RegAt y a := by
      change (M * B).RegAt y a
      rw [mul_comm]
      exact h
    exact (e.toHom.twist M).regAt h'
  refine ⟨hf.hom, ModSh.Hom.ext (funext fun y => LinearMap.ext fun (a : Y.scheme.Os y) => ?_)⟩
  change e y (s y * a) = a • onePole hy A ha.nonneg y
  rw [mul_comm]
  change e y ((a : Y.scheme.𝒪 y) • (show B.toMod y from s y)) = _
  rw [map_smul, he]

variable (p : Y.scheme ⟶ X.scheme) [IsFinite p] [IsDominant p]

/-- The forward arrow on the actual lines, with codomain in the requested order. -/
abbrev sectionPullH (L : X.scheme.Line) {B : Y.scheme.Line} {s : Y.scheme.Raw}
    (hs : B.Reg s) (q : ℤ) : L.toMod.H q →+ (B * p.lineMap L).toMod.H q :=
  (((p.lineMap L).toMod.smulMap s hs).H q).comp ((p.map𝒪.mapLine L).H q)

variable {ι : Type*} [Fintype ι] {D : ι → X.scheme.IdealSheafData}
    {E : ι → Y.scheme.IdealSheafData} {m c : ℕ} (hd : X.structural.SNC D)
    (he : Y.structural.SNC E) (mult : ∀ i, (D i).comap p = E i ^ m)
    (hm : 0 < m) (hc : c < m) (L : X.scheme.Line) {B : Y.scheme.Line}
    {s : Y.scheme.Raw} (hs : B.Reg s)
    (st : ∀ y, ((∏ i, E i) ^ c).stalk y = Ideal.span {s y})

include hd he mult hm hc st in
/-- The normalized trace splits the canonical two-step map. SNC already supplies
smoothness of both structural maps. No compatibility of `p` with the bases is used. -/
theorem snc_section_H_split (q : ℤ) :
    ∃ r : (B * p.lineMap L).toMod.H q →+ L.toMod.H q,
      LeftInverse r (sectionPullH p L hs q) := by
  let := hd.smooth
  let := he.smooth
  have hi : (∏ i, D i).IsCartier := isCartier_prod fun i _ => hd.isCartier i
  have hj : (∏ i, E i).IsCartier := isCartier_prod fun i _ => he.isCartier i
  have eq : (∏ i, D i).comap p = (∏ i, E i) ^ m := by
    rw [Scheme.IdealSheafData.comap_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => mult i
  obtain ⟨T,t,ht,et⟩ := hi.exists_line
  obtain ⟨W,hw⟩ := exists_cut_of_stalk (X := X) hi ht et
  obtain ⟨A,ha⟩ := exists_cut_of_stalk (X := Y) (hj.pow c) hs st
  have hb := poleBound_of_cartier_power p ht hw hj eq hc ha
  have hy := normal_of_smooth Y.structural
  obtain ⟨r,hr⟩ := pole_line_H_split p hy A ha.nonneg W hm (snc_cut_le_one hd hw) hb L q
  obtain ⟨v,hv⟩ := cut_twist_map hy hs ha (p.lineMap L)
  refine ⟨r.comp (v.H q), fun a => ?_⟩
  have h := hr a
  rw [poleLineMap, ModSh.Map.postcomp_H, ← hv, ModSh.Hom.comp_H] at h
  exact h

include hd he mult hm hc hs st in
/-- Nonvanishing ascends to the given line, including the case c = 0. -/
theorem snc_section_nonzero (q : ℤ) (h : ∃ a : L.toMod.H q, a ≠ 0) :
    ∃ b : (B * p.lineMap L).toMod.H q, b ≠ 0 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨_,hr⟩ := snc_section_H_split p hd he mult hm hc L hs st q
  exact ⟨sectionPullH p L hs q a, (map_ne_zero_iff _ hr.injective).mpr ha⟩

#check snc_section_H_split
#check snc_section_nonzero
#print axioms cut_equiv_one
#print axioms cut_twist_map
#print axioms snc_section_H_split
#print axioms snc_section_nonzero
end Q478.Power60.FieldTrace
