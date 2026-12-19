import Q478.GeometricEnumeration
import Q478.FormsCode
import Mathlib.Data.List.NodupEquivFin

/-!
# Enumeration of extendible classes (§§3 and 5)

`generic : I → Y` sends an integral object to its generic fibre. The intended relation on
`Y` is isomorphism over the ground field. Both maps are semantic. The machine only writes
codes in `B`, and different codes may represent isomorphic objects.

`Terminal.output_classes` gives the quotient of the original family table.
`Forms.cocycleRows_presentation` and `RowPresentation.terminal` provide leaves for
`RowPresentation.batches`. The resulting `RowPresentation.classes` describes the reader's
output. `enumerate_geometric_classes` runs this reader after the geometric search.
-/

namespace Q478

/-- The bijection is prescribed on every position of the actual list, including its order.
Taking the image in the quotient forgets the choice of an integral model. -/
def ClassEnumeration {I Y B : Type*} (iso : Setoid Y) (generic : I → Y) (decode : B → Y)
    (out : List B) : Prop :=
  ∃ e : Fin out.length ≃ Set.range (Quotient.mk iso ∘ generic),
    ∀ i, (e i).val = Quotient.mk iso (decode (out.get i))

namespace ClassEnumeration

variable {I Y B : Type*} {iso : Setoid Y} {generic : I → Y} {decode : B → Y} {out : List B}

/-- Transport exactness of the projected list to the positions of the original list. -/
theorem of_map (nd : (out.map (Quotient.mk iso ∘ decode)).Nodup)
    (mem : ∀ q, q ∈ out.map (Quotient.mk iso ∘ decode) ↔
      q ∈ Set.range (Quotient.mk iso ∘ generic)) :
    ClassEnumeration iso generic decode out := by
  classical
  let f := Quotient.mk iso ∘ decode
  let cast : Fin out.length ≃ Fin (out.map f).length := finCongr (List.length_map f).symm
  refine ⟨(cast.trans (nd.getEquiv _)).trans (Equiv.subtypeEquivRight mem), ?_⟩
  intro i
  change (out.map f).get (cast i) = f (out.get i)
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

/-- Recover the projected-list criterion from the position-level specification. -/
theorem map_spec (h : ClassEnumeration iso generic decode out) :
    (out.map (Quotient.mk iso ∘ decode)).Nodup ∧
    ∀ q, q ∈ out.map (Quotient.mk iso ∘ decode) ↔ q ∈ Set.range (Quotient.mk iso ∘ generic) := by
  obtain ⟨e, he⟩ := h
  let f := Quotient.mk iso ∘ decode
  constructor
  · rw [List.nodup_iff_injective_get]
    let cast : Fin (out.map f).length ≃ Fin out.length := finCongr (List.length_map f)
    intro i j hij
    apply cast.injective
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    exact hij
  · intro q
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      rw [Function.comp_apply, ← he]
      exact (e i).property
    · intro hq
      obtain ⟨i, hi⟩ := e.surjective ⟨q, hq⟩
      exact ⟨_, List.get_mem out i, (he i).symm.trans (congrArg Subtype.val hi)⟩

/-- Glue batches whose fibres cover the integral objects and are pairwise separated by
generic isomorphism. Membership in a fibre need not be decidable. -/
theorem flatMap {K : Type*} (atKey : I → K → Prop) (anchors : List K) (batch : K → List B)
    (cover : ∀ t, ∃ k ∈ anchors, atKey t k)
    (separate : anchors.Pairwise fun a b ↦
      ∀ t u, atKey t a → atKey u b → ¬ iso.r (generic t) (generic u))
    (each : ∀ k ∈ anchors, ClassEnumeration iso
      (fun t : {t // atKey t k} ↦ generic t.val) decode (batch k)) :
    ClassEnumeration iso generic decode (anchors.flatMap batch) := by
  apply of_map
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k hk ↦ (each k hk).map_spec.1, separate.imp_of_mem ?_⟩
    intro a b ha hb hab q hqa hqb
    obtain ⟨t, ht⟩ := ((each a ha).map_spec.2 q).mp hqa
    obtain ⟨u, hu⟩ := ((each b hb).map_spec.2 q).mp hqb
    exact hab t.val u.val t.property u.property (Quotient.exact (ht.trans hu.symm))
  · intro q
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, hq⟩
      obtain ⟨t, ht⟩ := ((each k hk).map_spec.2 q).mp hq
      exact ⟨t.val, ht⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨k, hk, htk⟩ := cover t
      exact ⟨k, hk, ((each k hk).map_spec.2 _).mpr ⟨⟨t, htk⟩, rfl⟩⟩

/-- In particular an object admitting no integral model cannot occur at any position. -/
theorem occurs_iff (h : ClassEnumeration iso generic decode out) (y : Y) :
    (∃ i : Fin out.length, iso.r (decode (out.get i)) y) ↔ ∃ t, iso.r (generic t) y := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht⟩ := (e i).property
    exact ⟨t, Quotient.exact (ht.trans ((he i).trans (Quotient.sound hi)))⟩
  · rintro ⟨t, ht⟩
    let q : Set.range (Quotient.mk iso ∘ generic) := ⟨Quotient.mk iso y, t, Quotient.sound ht⟩
    refine ⟨e.symm q, Quotient.exact ?_⟩
    rw [← he, e.apply_symm_apply]

/-- A generic object has exactly one matching output position iff it extends up to isomorphism. -/
theorem exactly_once (h : ClassEnumeration iso generic decode out) (y : Y) :
    (∃ t, iso.r (generic t) y) ↔ ∃! i : Fin out.length, iso.r (decode (out.get i)) y := by
  rw [← h.occurs_iff y]
  refine ⟨?_, ExistsUnique.exists⟩
  rintro ⟨i, hi⟩
  obtain ⟨e, he⟩ := h
  refine ⟨i, hi, fun j hj ↦ e.injective (Subtype.ext ?_)⟩
  rw [he, he]
  exact (Quotient.sound hj).trans (Quotient.sound hi).symm

/-- Two searches can use different code types and representatives. They have a unique
reindexing that preserves the represented isomorphism class at every position. -/
theorem unique_reindex {C : Type*} {read : C → Y} {other : List C}
    (h : ClassEnumeration iso generic decode out) (k : ClassEnumeration iso generic read other) :
    ∃! p : Fin out.length ≃ Fin other.length,
      ∀ i, iso.r (decode (out.get i)) (read (other.get (p i))) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨e.trans f.symm, ?_, ?_⟩
  · intro i
    apply Quotient.exact (s := iso)
    rw [← he, ← hf, Equiv.trans_apply, f.apply_symm_apply]
  · intro p hp
    apply Equiv.ext
    intro i
    apply f.injective
    rw [Equiv.trans_apply, f.apply_symm_apply]
    exact Subtype.ext ((hf _).trans ((Quotient.sound (hp i)).symm.trans (he i).symm))

end ClassEnumeration

namespace Forms

/-- A finite comparison table only needs to be correct on the input rows. In particular,
no decision procedure for isomorphism on the ambient type is required. -/
theorem orbitReps_congr_on {A : Type*} {R T : A → A → Prop} [DecidableRel R] [DecidableRel T]
    (xs : List A) (agree : ∀ a ∈ xs, ∀ b ∈ xs, R a b ↔ T a b) :
    orbitReps R xs = orbitReps T xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih fun b hb c hc ↦
      agree b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have tests : (orbitReps T xs).any (fun b ↦ decide (R a b)) = true ↔
        (orbitReps T xs).any (fun b ↦ decide (T a b)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      apply exists_congr
      intro b
      exact and_congr_right fun hb ↦ agree a List.mem_cons_self b
        (List.mem_cons_of_mem _ (orbitReps_subset T xs hb))
    simp only [orbitReps, tail, tests]

variable {A B I Y : Type*} {V G : Type} {F : A → Type} {W : ∀ a, F a → Type} [DecidableEq V]

/-- Lift the actual filtered list of codes to the essential image of `generic`.
`split` concerns the unfiltered candidates and allows repetitions. `gauge` and `extend`
are needed only on these candidates. Even the comparison outside this table is immaterial. -/
theorem integralForms_classes (R : A → A → Prop) [DecidableRel R] (xs : List A)
    (emit : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G) (S : List V) (chosen : ∀ a, F a)
    (iso : Setoid Y) (generic : I → Y) (decode : B → Y)
    (split : ∀ t, ∃ a ∈ xs, iso.r (generic t) (decode (emit a)))
    (gauge : ∀ a ∈ xs, ∀ b ∈ xs, R a b ↔ iso.r (decode (emit a)) (decode (emit b)))
    (extend : ∀ a ∈ xs, (atlas a).localCriterion S ↔ ∃ t, iso.r (generic t) (decode (emit a))) :
    ClassEnumeration iso generic decode (integralForms R xs emit atlas S chosen) := by
  classical
  let q := (Quotient.mk iso ∘ decode) ∘ emit
  let T := fun a b ↦ q a = q b
  have hT : Equivalence T := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  have proj : (integralForms R xs emit atlas S chosen).map (Quotient.mk iso ∘ decode) =
      integralForms T xs q atlas S chosen := by
    have h := orbitReps_congr_on (R := R) (T := T) xs fun a ha b hb ↦
      (gauge a ha b hb).trans ⟨Quotient.sound, Quotient.exact⟩
    unfold integralForms
    rw [List.map_map, h]
  apply ClassEnumeration.of_map
  · rw [proj]
    exact integralForms_nodup T xs q atlas S chosen fun _ _ h ↦ h
  · intro z
    rw [proj]
    refine mem_integralForms_iff T hT xs q atlas S chosen
      (· ∈ Set.range (Quotient.mk iso ∘ generic)) ?_ (fun _ _ h ↦ h) ?_ z
    · rintro _ ⟨t, rfl⟩
      obtain ⟨a, ha, ht⟩ := split t
      exact ⟨a, ha, (Quotient.sound ht).symm⟩
    · intro a ha
      rw [extend a ha]
      exact exists_congr fun _ ↦ ⟨Quotient.exact, Quotient.sound⟩

end Forms

namespace Terminal

variable {B : Type} {eligible : B → Prop} (d : Terminal B eligible)

/-- The actual relation used for orbit removal in the terminal table. -/
def familySetoid : Setoid d.A := ⟨d.R, d.equiv⟩

/-- The local condition is imposed on listed families. Off the table `extend` gives no data. -/
def extendible (q : Quotient d.familySetoid) : Prop :=
  ∃ a ∈ d.xs, Quotient.mk d.familySetoid a = q ∧ (d.atlas a).localCriterion d.S

/-- The class code factors through the quotient of all families, including unlisted ones. -/
def classCode : Quotient d.familySetoid → B :=
  Quotient.lift d.descend (fun a b h ↦ d.invariant a b h)

theorem classCode_injective : Function.Injective d.classCode := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  exact fun a b h ↦ Quotient.sound (d.reflect a b h)

theorem extendible_iff (q : Quotient d.familySetoid) :
    d.extendible q ↔ eligible (d.classCode q) := by
  constructor
  · rintro ⟨a, ha, rfl, h⟩
    exact (d.extend a ha).mpr h
  · intro h
    obtain ⟨a, ha, he⟩ := d.split _ h
    exact ⟨a, ha, d.classCode_injective he, (d.extend a ha).mp (he.symm ▸ h)⟩

/-- Applies both to `d.output` and to any run of `enumerate_geometric` for the same eligibility
predicate. The `Fin` index refers to the returned code list itself. -/
theorem classes_of_exact {out : List B} (exactList : out.Nodup ∧ ∀ b, b ∈ out ↔ eligible b) :
    ∃ e : Fin out.length ≃ {q // d.extendible q}, ∀ i, d.classCode (e i).val = out.get i := by
  classical
  let read : {q // d.extendible q} → {b // b ∈ out} := fun q ↦
    ⟨d.classCode q.val, (exactList.2 _).mpr ((d.extendible_iff _).mp q.property)⟩
  have bij : Function.Bijective read := by
    constructor
    · exact fun _ _ h ↦ Subtype.ext (d.classCode_injective (congrArg Subtype.val h))
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha, rfl⟩ := d.split b ((exactList.2 _).mp hb)
      exact ⟨⟨Quotient.mk d.familySetoid a, a, ha, rfl,
        (d.extend a ha).mp ((exactList.2 _).mp hb)⟩, rfl⟩
  let f := Equiv.ofBijective read bij
  let g := exactList.1.getEquiv out
  exact ⟨g.trans f.symm, fun i ↦ congrArg Subtype.val (f.apply_symm_apply (g i))⟩

/-- For the upstream terminal list this uses only the original fields of `Terminal`. -/
theorem output_classes :
    ∃ e : Fin d.output.length ≃ {q // d.extendible q},
      ∀ i, d.classCode (e i).val = d.output.get i :=
  d.classes_of_exact d.exact_output

open Forms

/-- Write representative codes alongside the local Boolean tables. Here `B` is the
semantic type of `d`, while `Code` alone is passed to the reader. -/
def rows {Code : Type} (emit : d.A → Code) : List (Code × PlaceCode) :=
  letI := d.placesDec
  letI := d.dec
  encodeFormRows d.R emit d.atlas d.S d.chosen d.xs

/-- Commutativity holds as ordered lists. Correct representation is needed only on the
input table, and two distinct codes are allowed to have the same semantic value. -/
theorem map_readForms_rows {Code : Type} (emit : d.A → Code) (value : Code → B)
    (correct : ∀ a ∈ d.xs, value (emit a) = d.descend a) :
    (readForms (d.rows emit)).map value = d.output := by
  let _ := d.placesDec
  let _ := d.dec
  unfold rows output
  rw [readForms_encodeFormRows]
  unfold integralForms
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact correct a (orbitReps_subset d.R d.xs (List.mem_filter.mp ha).1)

/-- The semantic terminal is allowed to descend directly to a noncomputable quotient.
Only `emit` and the Boolean tests are used to form the concrete reader's input. -/
theorem readForms_classes {I : Type*} {Y Code : Type} {iso : Setoid Y} {generic : I → Y}
    (table : Terminal (Quotient iso) (· ∈ Set.range (Quotient.mk iso ∘ generic)))
    (emit : table.A → Code) (decode : Code → Y)
    (correct : ∀ a ∈ table.xs, Quotient.mk iso (decode (emit a)) = table.descend a) :
    ClassEnumeration iso generic decode (readForms (table.rows emit)) := by
  have h := table.map_readForms_rows emit (Quotient.mk iso ∘ decode) correct
  apply ClassEnumeration.of_map <;> rw [h]
  · exact table.exact_output.1
  · exact table.exact_output.2

end Terminal

open TopologicalSpace Forms

theorem Forms.readForms_flatMap {K : Type*} {Code : Type} (ks : List K)
    (batch : K → List (Code × PlaceCode)) :
    readForms (ks.flatMap batch) = ks.flatMap (fun k ↦ readForms (batch k)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    simp only [readForms, List.filter_append, List.map_append]

universe u

/-- A presentation describes the raw rows before any local test. At a geometric split,
the anchor of each model is isomorphic to a listed point. The two comparison tests
only need to agree with isomorphism on their own input lists. Only the anchors kept
by `orbitReps` require batches. -/
inductive RowPresentation {Y : Type*} {Code : Type} (iso : Setoid Y) (decode : Code → Y) :
    {I : Type u} → (I → Y) → List (Code × PlaceCode) → Prop where
  | table {I : Type u} {generic : I → Y} {A V G : Type} {F : A → Type} {W : ∀ a, F a → Type}
      [DecidableEq V] (R : A → A → Prop) [DecidableRel R] (xs : List A) (emit : A → Code)
      (atlas : ∀ a, PlaceData V (F a) (W a) G) (S : List V) (chosen : ∀ a, F a)
      (split : ∀ t, ∃ a ∈ xs, iso.r (generic t) (decode (emit a)))
      (gauge : ∀ a ∈ xs, ∀ b ∈ xs, R a b ↔ iso.r (decode (emit a)) (decode (emit b)))
      (extend : ∀ a ∈ xs, (atlas a).localCriterion S ↔ ∃ t, iso.r (generic t) (decode (emit a))) :
      RowPresentation iso decode generic (encodeFormRows R emit atlas S chosen xs)
  | batches {I : Type u} {generic : I → Y} {K : Type} (geo : Setoid K)
      (R : K → K → Prop) [DecidableRel R] (points : List K)
      (agree : ∀ a ∈ points, ∀ b ∈ points, R a b ↔ geo.r a b) (anchor : I → K)
      (cover : ∀ t, ∃ k ∈ points, geo.r (anchor t) k)
      (compatible : ∀ t u, iso.r (generic t) (generic u) → geo.r (anchor t) (anchor u))
      (batch : K → List (Code × PlaceCode))
      (present : ∀ k ∈ orbitReps R points, RowPresentation iso decode
        (fun t : {t // geo.r (anchor t) k} ↦ generic t.val) (batch k)) :
      RowPresentation iso decode generic ((orbitReps R points).flatMap batch)

/-- Distinct geometric batches cannot produce isomorphic generic fibres, even when
their splitting fields, family types, and tests differ. This includes the empty node. -/
theorem RowPresentation.classes {I Y : Type*} {Code : Type} {iso : Setoid Y}
    {decode : Code → Y} {generic : I → Y} {rows : List (Code × PlaceCode)}
    (h : RowPresentation iso decode generic rows) :
    ClassEnumeration iso generic decode (readForms rows) := by
  induction h with
  | table R xs emit atlas S chosen split gauge extend =>
    rw [readForms_encodeFormRows]
    exact integralForms_classes R xs emit atlas S chosen _ _ _ split gauge extend
  | batches geo R points agree anchor cover compatible batch _ ih =>
    classical
    have reps := orbitReps_congr_on (R := R) (T := geo.r) points agree
    rw [readForms_flatMap]
    refine ClassEnumeration.flatMap (fun t k ↦ geo.r (anchor t) k) _ _ ?_ ?_ ih
    · rw [reps]
      intro t
      obtain ⟨x, hx, htx⟩ := cover t
      obtain ⟨k, hk, hxk⟩ := orbitReps_cover geo.r geo.iseqv points hx
      exact ⟨k, hk, geo.trans htx hxk⟩
    · rw [reps]
      apply (orbitReps_pairwise geo.r points).imp
      intro a b hab t u ht hu htu
      exact hab (geo.trans (geo.symm ht) (geo.trans (compatible t u htu) hu))

/-- Convert a semantic `Terminal` to a leaf by reading its fields on the candidate table.
In particular the input comparison need never be run on the quotient. -/
theorem RowPresentation.terminal {I : Type*} {Y Code : Type} {iso : Setoid Y}
    {generic : I → Y} {decode : Code → Y}
    (d : Terminal (Quotient iso) (· ∈ Set.range (Quotient.mk iso ∘ generic)))
    (emit : d.A → Code)
    (correct : ∀ a ∈ d.xs, Quotient.mk iso (decode (emit a)) = d.descend a) :
    RowPresentation iso decode generic (d.rows emit) := by
  let _ := d.placesDec
  let _ := d.dec
  refine .table d.R d.xs emit d.atlas d.S d.chosen ?_ ?_ ?_
  · intro t
    obtain ⟨a, ha, ht⟩ := d.split _ ⟨t, rfl⟩
    exact ⟨a, ha, Quotient.exact ((correct a ha).trans ht).symm⟩
  · intro a ha b hb
    have h : d.R a b ↔ d.descend a = d.descend b := ⟨d.invariant a b, d.reflect a b⟩
    rw [h, ← correct a ha, ← correct b hb]
    exact ⟨Quotient.exact, Quotient.sound⟩
  · intro a ha
    rw [← d.extend a ha, ← correct a ha]
    exact exists_congr fun _ ↦ ⟨Quotient.exact, Quotient.sound⟩

namespace Forms

variable {I Y : Type*} {V G : Type} [DecidableEq V]

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Arrow : Γ → Type*} [∀ σ, DecidableEq (Arrow σ)]
  {Factors : ℕ → Type} {Places : ∀ a, Factors a → Type}

/-- Build a leaf directly from the Boolean cocycle search and local tables. Failed
indices are never compared or tested for integrality. Apply `RowPresentation.classes`
to obtain the position bijection for the result of the final reader. -/
theorem cocycleRows_presentation
    (prodArrow : ∀ σ τ : Γ, Arrow σ → Arrow τ → Arrow (σ * τ))
    (candidate : ℕ → ∀ σ, Arrow σ) (indices : List ℕ)
    (R : ℕ → ℕ → Prop) [DecidableRel R] {Code : Type} (emit : ℕ → Code)
    (atlas : ∀ a, PlaceData V (Factors a) (Places a) G) (S : List V) (chosen : ∀ a, Factors a)
    (iso : Setoid Y) (generic : I → Y) (decode : Code → Y)
    (split : ∀ t, ∃ a ∈ indices, ArrowCocycle prodArrow (candidate a) ∧
      iso.r (generic t) (decode (emit a)))
    (gauge : ∀ a ∈ indices, ArrowCocycle prodArrow (candidate a) →
      ∀ b ∈ indices, ArrowCocycle prodArrow (candidate b) →
        (R a b ↔ iso.r (decode (emit a)) (decode (emit b))))
    (extend : ∀ a ∈ indices, ArrowCocycle prodArrow (candidate a) →
      ((atlas a).localCriterion S ↔ ∃ t, iso.r (generic t) (decode (emit a)))) :
    RowPresentation iso decode generic (encodeFormRows R emit atlas S chosen
      (searchCocycleCodes (indices.map fun a ↦ (a, cocycleChecks prodArrow (candidate a))))) := by
  apply RowPresentation.table
  · intro t
    obtain ⟨a, ha, hc, ht⟩ := split t
    exact ⟨a, (mem_searchCocycleCodes_iff ..).mpr ⟨ha, hc⟩, ht⟩
  · intro a ha b hb
    obtain ⟨h₁, h₂⟩ := (mem_searchCocycleCodes_iff ..).mp ha
    obtain ⟨h₃, h₄⟩ := (mem_searchCocycleCodes_iff ..).mp hb
    exact gauge a h₁ h₂ b h₃ h₄
  · intro a ha
    obtain ⟨h₁, h₂⟩ := (mem_searchCocycleCodes_iff ..).mp ha
    exact extend a h₁ h₂

end Forms

/-- Recover a checked terminal result of the same `rfindOpt`/`fix` loop as in
`enumerate_geometric`, without assuming a canonical set of output codes. Minimize the
closed state among interpretations yielding the same partial value as the initial state. -/
theorem geometric_checked_stop {S A : Type} (check : S → ℕ → Option (A ⊕ S))
    {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    (G : Type) [Group G] [MulAction G X] (cont : ∀ g : G, Continuous (fun x : X => g • x))
    (target : Set X) (rep : S → Closeds X → Prop)
    (found : ∀ s Z, rep s Z → target ⊆ Z → ∃ n r, check s n = some r)
    (progress : ∀ s Z n t, rep s Z → target ⊆ Z → check s n = some (.inr t) →
      ∃ c : CutData Z target, ∀ U : Set X, (Subtype.val : Z → X) ⁻¹' U = c.removed →
        ∀ W : Closeds X, (W : Set X) = (Z : Set X) \ Desc.conjugateOpen G U → rep t W)
    (stable : ∀ g : G, ∀ x ∈ target, g • x ∈ target) (s₀ : S) (hs₀ : rep s₀ ⊤) :
    ∃ a ∈ PFun.fix (fun s ↦ Nat.rfindOpt (check s)) s₀,
      ∃ s Z n, rep s Z ∧ target ⊆ Z ∧ check s n = some (.inl a) := by
  let step := fun s ↦ Nat.rfindOpt (check s)
  let nodes : Set (Closeds X) := {Z | ∃ s, rep s Z ∧ target ⊆ Z ∧
    PFun.fix step s₀ = PFun.fix step s}
  have start : nodes.Nonempty := ⟨⊤, s₀, hs₀, Set.subset_univ _, rfl⟩
  obtain ⟨Z, ⟨s, hs, ht, he⟩, minimal⟩ := wellFounded_lt.has_min nodes start
  have hd : (step s).Dom := Nat.rfindOpt_dom.mpr (found s Z hs ht)
  obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hr
  cases r with
  | inl a =>
    refine ⟨a, ?_, s, Z, n, hs, ht, hn⟩
    rw [he]
    exact PFun.fix_stop hr
  | inr t =>
    obtain ⟨c, hnext⟩ := progress s Z n t hs ht hn
    obtain ⟨U, ho, hnU, hdj, hU⟩ := c.sound ht
    obtain ⟨closed, strict, keep⟩ :=
      Desc.removeConjugateOpen G cont Z.isClosed ho hnU ht stable hdj
    exact (minimal ⟨_, closed⟩ ⟨t, hnext U hU _ rfl, keep, he.trans (PFun.fix_fwd_eq hr)⟩
      strict).elim

/-- The checker supplies *unfiltered* orbit rows with local tables. The uniform partial
recursive function runs the reader itself. Its code is fixed before choosing the space,
the notion of isomorphism, the generic-fibre map, or any terminal presentation. -/
theorem enumerate_geometric_classes {S B : Type} [Primcodable S] [Primcodable B]
    (check : S → ℕ → Option (List (B × PlaceCode) ⊕ S)) (hc : Computable₂ check) :
    ∃ f : S → Part (List B), Partrec f ∧
      ∀ (X : Type) [TopologicalSpace X] [NoetherianSpace X]
        (G : Type) [Group G] [MulAction G X],
        (∀ g : G, Continuous (fun x : X => g • x)) →
        ∀ (target : Set X) (rep : S → Closeds X → Prop)
          (I Y : Type*) (iso : Setoid Y) (generic : I → Y) (decode : B → Y),
        (∀ s Z, rep s Z → target ⊆ Z → ∃ n r, check s n = some r) →
        (∀ s Z n rows, rep s Z → target ⊆ Z → check s n = some (.inl rows) →
          RowPresentation iso decode generic rows) →
        (∀ s Z n t, rep s Z → target ⊆ Z → check s n = some (.inr t) →
          ∃ c : CutData Z target, ∀ U : Set X, (Subtype.val : Z → X) ⁻¹' U = c.removed →
            ∀ W : Closeds X, (W : Set X) = (Z : Set X) \ Desc.conjugateOpen G U → rep t W) →
        (∀ g : G, ∀ x ∈ target, g • x ∈ target) →
        ∀ s, rep s ⊤ → ∃ out ∈ f s, ClassEnumeration iso generic decode out := by
  let loop := PFun.fix (fun s ↦ Nat.rfindOpt (check s))
  have hl : Partrec loop := Partrec.fix (Partrec.rfindOpt hc)
  refine ⟨fun s ↦ (loop s).map readForms, hl.map (g := fun _ ↦ readForms)
    (readForms_primrec.to_comp.comp Computable.snd).to₂, ?_⟩
  intro X top noeth G grp act cont target rep I Y iso generic decode found last progress stable s hs
  obtain ⟨rows, hr, t, Z, n, ht, hz, hn⟩ :=
    geometric_checked_stop check G cont target rep found progress stable s hs
  exact ⟨_, Part.mem_map readForms hr, (last t Z n rows ht hz hn).classes⟩

end Q478
