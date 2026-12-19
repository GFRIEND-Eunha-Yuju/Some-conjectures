import WholeSpreadAction

/-! # Compatible quasi-compact opens along a good tower

Spread one open, not independent choices at each stage. Inclusion is detected
on a tail by the spectral limit, including on the tower of action arrows;
no transition or projection from the apex is assumed to be surjective. -/

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

universe u
section Opens
variable {I : Type u} [Preorder I] {X Y : Tower I}

namespace OpenSpread

/-- The upper constraint can be the inverse image of any fixed open. -/
theorem const_preimage {Z : Scheme.{u}} {f : ∀ i, X.obj i ⟶ Z}
    (hf : X.Natural (Tower.const I Z) f) (V : Z.Opens) :
    X.OpenFamily (fun i ↦ f i ⁻¹ᵁ V) := by
  have hV : (Tower.const I Z).OpenFamily (fun _ ↦ V) :=
    fun _ _ _ ↦ Scheme.Hom.id_preimage _
  exact hV.preimage hf

variable [OrderTop I] [Stages I] [X.Good] {U V : ∀ i, (X.obj i).Opens}

/-- The right-hand family need not be quasi-compact. -/
theorem eventually_le (hU : X.OpenFamily U) (hV : X.OpenFamily V)
    (hc : ∀ i, IsCompact (U i : Set (X.obj i))) (h : U ⊤ ≤ V ⊤) :
    ∀ᶠ i in stages I, U i ≤ V i := by
  obtain ⟨i, hi⟩ := exists_stage I
  have e : X.map le_top ⁻¹ᵁ U i ≤ X.map le_top ⁻¹ᵁ V i := by
    rw [hU le_top, hV le_top]; exact h
  filter_upwards [eventually_ge_stages hi, X.eventually_preimage_le hi (hc i) e] with j hj hj'
  rw [← hU hj, ← hV hj]
  exact hj' hj

/-- Two compatible quasi-compact opens with the same apex agree on a tail. -/
theorem eventually_eq (hU : X.OpenFamily U) (hV : X.OpenFamily V)
    (hc : ∀ i, IsCompact (U i : Set (X.obj i))) (hd : ∀ i, IsCompact (V i : Set (X.obj i)))
    (h : U ⊤ = V ⊤) : ∀ᶠ i in stages I, U i = V i := by
  filter_upwards [eventually_le hU hV hc h.le, eventually_le hV hU hd h.ge] with i e e'
  exact le_antisymm e e'

variable [Y.Good] {f g : ∀ i, Y.obj i ⟶ X.obj i}

omit [Stages I] in
/-- On good towers any levelwise map pulls a quasi-compact family back to one. -/
theorem compact_preimage (f : ∀ i, Y.obj i ⟶ X.obj i)
    (hc : ∀ i, IsCompact (U i : Set (X.obj i))) (i : I) :
    IsCompact (f i ⁻¹ᵁ U i : Set (Y.obj i)) := by
  have : QuasiCompact (f i) := quasiCompact_of_compactSpace _
  exact (f i).isCompact_preimage (hc i)

/-- Compare inverse images by two varying operators, not necessarily cartesian. -/
theorem eventually_preimage_le (hf : Y.Natural X f) (hg : Y.Natural X g)
    (hU : X.OpenFamily U) (hV : X.OpenFamily V) (hc : ∀ i, IsCompact (U i : Set (X.obj i)))
    (h : f ⊤ ⁻¹ᵁ U ⊤ ≤ g ⊤ ⁻¹ᵁ V ⊤) :
    ∀ᶠ i in stages I, f i ⁻¹ᵁ U i ≤ g i ⁻¹ᵁ V i :=
  eventually_le (hU.preimage hf) (hV.preimage hg) (compact_preimage f hc) h

theorem eventually_preimage_eq (hf : Y.Natural X f) (hg : Y.Natural X g)
    (hU : X.OpenFamily U) (hc : ∀ i, IsCompact (U i : Set (X.obj i)))
    (h : f ⊤ ⁻¹ᵁ U ⊤ = g ⊤ ⁻¹ᵁ U ⊤) :
    ∀ᶠ i in stages I, f i ⁻¹ᵁ U i = g i ⁻¹ᵁ U i :=
  eventually_eq (hU.preimage hf) (hU.preimage hg) (compact_preimage f hc)
    (compact_preimage g hc) h

/-- First find one model of the open. Only then impose the upper constraint
by pulling that model farther up the tower. -/
theorem descends_le (hV : X.OpenFamily V) (U : (X.obj ⊤).Opens)
    (hc : IsCompact (U : Set (X.obj ⊤))) (hle : U ≤ V ⊤) :
    ∀ᶠ i in stages I, ∃ W : (X.obj i).Opens,
      IsCompact (W : Set (X.obj i)) ∧ X.map le_top ⁻¹ᵁ W = U ∧ W ≤ V i := by
  obtain ⟨i, hi, W, hw, e⟩ := (X.descends_open U hc).exists_stage
  have h : X.map le_top ⁻¹ᵁ W ≤ X.map le_top ⁻¹ᵁ V i := by
    rw [e, hV le_top]; exact hle
  filter_upwards [eventually_ge_stages hi, X.eventually_preimage_le hi hw h] with j hj hj'
  exact ⟨X.map hj ⁻¹ᵁ W, (X.map hj).isCompact_preimage hw,
    by rw [← Scheme.Hom.comp_preimage, X.map_comp]; exact e, (hj' hj).trans_eq (hV hj)⟩

end OpenSpread

variable [OrderTop I] [Stages I] [X.Good]

/-- A *single* family on the entire tail, with its good tower of open subschemes.
For a constraint `U ≤ f ⊤ ⁻¹ᵁ V`, use `OpenSpread.const_preimage hf V`, or
`hV.preimage hf` when the target open itself varies compatibly. -/
theorem spread_open_le_tower {V : ∀ i, (X.obj i).Opens} (hV : X.OpenFamily V)
    (U : (X.obj ⊤).Opens) (hc : IsCompact (U : Set (X.obj ⊤))) (hle : U ≤ V ⊤) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (W : ∀ j : Tower.After hi, (X.obj j.val).Opens) (hW : (X.after hi).OpenFamily W),
        W ⊤ = U ∧ (∀ j, IsCompact (W j : Set (X.obj j.val))) ∧ (∀ j, W j ≤ V j.val) ∧
        hW.tower.Good ∧ hW.tower.Cartesian (X.after hi) (fun j ↦ (W j).ι) := by
  filter_upwards [OpenSpread.descends_le hV U hc hle] with i h hi
  obtain ⟨W, hw, e, le⟩ := h
  let F (j : Tower.After hi) := X.map j.le ⁻¹ᵁ W
  have hf : (X.after hi).OpenFamily F := (X.after hi).openFamily_bot W
  have hfc : ∀ j, IsCompact (F j : Set (X.obj j.val)) := fun j ↦ (X.map j.le).isCompact_preimage hw
  refine ⟨F, hf, e, hfc, ?_, hf.good hfc, hf.cartesian⟩
  intro j
  rw [← hV j.le]
  exact fun _ hx ↦ le hx

/-- Unconstrained version, keeping the apex open and every cartesian square. -/
theorem spread_open_tower (X : Tower I) [X.Good]
    (U : (X.obj ⊤).Opens) (hc : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (W : ∀ j : Tower.After hi, (X.obj j.val).Opens) (hW : (X.after hi).OpenFamily W),
        W ⊤ = U ∧ (∀ j, IsCompact (W j : Set (X.obj j.val))) ∧
        hW.tower.Good ∧ hW.tower.Cartesian (X.after hi) (fun j ↦ (W j).ι) := by
  have hV : X.OpenFamily (fun _ ↦ ⊤) := fun _ _ _ ↦ rfl
  filter_upwards [spread_open_le_tower hV U hc le_top] with i h hi
  obtain ⟨W, hW, e, hq, -, hg, hs⟩ := h hi
  exact ⟨W, hW, e, hq, hg, hs⟩

end Opens

open ActionSpread
section Actions
variable {S : Scheme.{0}} {D : Atlas S} {I : Type} [Preorder I] [OrderTop I] [Stages I]
  {X B : Tower I} [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t]
  {a : ∀ i, X.obj i ⟶ D.U} {π : ∀ i, X.obj i ⟶ B.obj i}
  (ha : X.Natural (Tower.const I D.U) a)

include ha in
/-- Saturation for a given equivariant family of actions. The comparison is
on the actual arrow schemes; no finite presentation of the actions is needed. -/
theorem ActionSpread.eventually_saturated (A : ∀ i, AtlasAction D (a i) (π i))
    (he : ∀ ⦃i j⦄ (e : i ≤ j), ((A j).compBase (B.map e)).Equivariant (A i) (X.map e))
    {U : ∀ i, (X.obj i).Opens} (hU : X.OpenFamily U) (hc : ∀ i, IsCompact (U i : Set (X.obj i)))
    (hs : (A ⊤).Saturated (U ⊤)) : ∀ᶠ i in stages I, (A i).Saturated (U i) := by
  have : (arrows D ha).Good := arrows_good ha
  have hm : (arrows D ha).Natural X (fun i ↦ (A i).act) := by
    intro i j e
    rw [arrows_map ha e]
    have hh : ((A j).compBase (B.map e)).Equivariant (A i) (X.map e) := he e
    exact hh.operator (anchor_map ha e)
  exact OpenSpread.eventually_preimage_eq hm (snd_cartesian ha).natural hU hc hs

variable [LocallyOfFiniteType D.p] {b : ∀ i, B.obj i ⟶ S}

include ha in
/-- Simultaneous descent from just the apex action and saturated open. A single
bound works for *all* later indices, with equivariance for each pair of them.
The upper open need not be saturated, nor need it be quasi-compact. -/
theorem spread_saturated_open_tower (hπ : X.Cartesian B π)
    (hfp : ∀ i, LocallyOfFinitePresentation (π i)) (hb : ∀ i, a i ≫ D.p = π i ≫ b i)
    (A : AtlasAction D (a ⊤) (π ⊤)) {V : ∀ i, (X.obj i).Opens} (hV : X.OpenFamily V)
    (U : (X.obj ⊤).Opens) (hc : IsCompact (U : Set (X.obj ⊤))) (hle : U ≤ V ⊤)
    (hs : A.Saturated U) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (W : ∀ j : Tower.After hi, (X.obj j.val).Opens) (hW : (X.after hi).OpenFamily W)
        (C : ∀ j : Tower.After hi, AtlasAction D (a j.val) (π j.val)),
        W ⊤ = U ∧ C ⊤ = A ∧ (∀ j, IsCompact (W j : Set (X.obj j.val))) ∧
        (∀ j, W j ≤ V j.val) ∧ hW.tower.Good ∧
        hW.tower.Cartesian (X.after hi) (fun j ↦ (W j).ι) ∧ (∀ j, (C j).Saturated (W j)) ∧
        ∀ ⦃j k⦄ (e : j ≤ k), ((C k).compBase ((B.after hi).map e)).Equivariant
          (C j) ((X.after hi).map e) := by
  have : (arrows D ha).Good := arrows_good ha
  have hd := hπ.descends_natural hfp ((snd_cartesian ha).natural.comp hπ.natural) A.act A.over
  obtain ⟨i, hi, hm, hw⟩ := (hd.and (spread_open_le_tower hV U hc hle)).exists_stage
  obtain ⟨m, hn, ho, he⟩ := hm hi
  obtain ⟨W, hW, eW, hq, hl, -, -⟩ := hw hi
  have hn' : (arrows D (ha.after hi)).Natural (X.after hi) m := hn
  have ht := eventually_action (ha.after hi) hn' (hπ.after hi)
    (fun j ↦ by have := hfp j.val; infer_instance) ho A he
    (b := fun j ↦ b j.val) (fun j ↦ hb j.val)
  have : (arrows D (ha.after hi)).Good := arrows_good (ha.after hi)
  have hs' := OpenSpread.eventually_preimage_eq hn' (snd_cartesian (ha.after hi)).natural hW hq
    (by rw [he, eW]; exact hs)
  -- Both conditions concern the same operator and the same open. Reindex
  -- their common tail directly in I, avoiding a nested After in the result.
  obtain ⟨j, hj, h⟩ := eventually_stages.mp (ht.and hs')
  filter_upwards [eventually_ge_stages (Tower.After.ne hj)] with l hjl hl'
  let r (k : Tower.After hl') : Tower.After hi := ⟨k.val, j.le.trans (hjl.trans k.le)⟩
  have hr (k : Tower.After hl') : j ≤ r k := hjl.trans k.le
  choose C hC using fun k ↦ (h (r k) (hr k)).1
  let F (k : Tower.After hl') := W (r k)
  have hF : (X.after hl').OpenFamily F := fun k n e ↦ hW (show r k ≤ r n from e)
  have hfc : ∀ k, IsCompact (F k : Set (X.obj k.val)) := fun k ↦ hq (r k)
  refine ⟨F, hF, C, eW, ?_, hfc, fun k ↦ hl (r k), hF.good hfc, hF.cartesian, ?_, ?_⟩
  · have eq : (C ⊤).act = A.act := (hC ⊤).trans he
    suffices ∀ E : AtlasAction D (a ⊤) (π ⊤), E.act = A.act → E = A from this _ eq
    intro E
    cases E
    cases A
    rw [AtlasAction.mk.injEq]
    exact id
  · intro k
    unfold AtlasAction.Saturated
    rw [hC k]
    exact (h (r k) (hr k)).2
  · intro k n e
    have eq : (arrows D ha).map (show k.val ≤ n.val from e) ≫ (C k).act =
        (C n).act ≫ (X.after hl').map e := by
      rw [hC k, hC n]
      exact hn (show r k ≤ r n from e)
    rw [arrows_map ha] at eq
    intro P r' x y hxy
    exact (C n).projects (anchor_map ha _) eq hxy

end Actions

#print axioms OpenSpread.const_preimage
#print axioms OpenSpread.eventually_le
#print axioms OpenSpread.eventually_eq
#print axioms OpenSpread.compact_preimage
#print axioms OpenSpread.eventually_preimage_le
#print axioms OpenSpread.eventually_preimage_eq
#print axioms OpenSpread.descends_le
#print axioms spread_open_le_tower
#print axioms spread_open_tower
#print axioms ActionSpread.eventually_saturated
#print axioms spread_saturated_open_tower
end
end Positive.Whole
