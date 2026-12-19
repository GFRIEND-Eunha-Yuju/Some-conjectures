import WholeArrowDescent
import WholeEquivariantDescent

/-! # Spreading an atlas action along a good tower

The apex need not cover any finite stage.  Spread a single operator, keep its
naturality on a tail, and spread the equations on the object, arrow and
composable-pair towers.  The last tower is only needed after the anchor
identity holds.  All action laws are recovered on arbitrary scheme tests. -/

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech Positive.Active
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}

namespace AtlasAction
variable {Z W : Scheme.{0}} {a : Z ⟶ D.U} {π : Z ⟶ W}

/-- Universal unit and multiplication equations suffice, with no monicity
of the graph and no reducedness condition on the tests. -/
def ofDiagrams (m : pullback D.t a ⟶ Z)
    (ho : m ≫ π = pullback.snd D.t a ≫ π) (hs : m ≫ a = pullback.fst D.t a ≫ D.s)
    (hu : NormAction.unit D a ≫ m = 𝟙 Z)
    (hm : NormAction.multiply D a m hs ≫ m = pullback.fst (pullback.snd D.t a) m ≫ m) :
    AtlasAction D a π where
  act := m
  source := hs
  «over» := ho
  unit := by
    intro P x
    have h : Carries m ((𝟙 Z) ≫ a ≫ D.unit) (𝟙 Z) (𝟙 Z) := by
      rw [Category.id_comp]
      exact ⟨by simp, hu⟩
    simpa only [Category.id_comp, Category.comp_id] using h.precomp x
  cocycle := by
    rintro P r s x y z e ⟨es, hy⟩ ⟨er, hz⟩
    let u := pullback.lift r y er
    let v := pullback.lift s x es
    have huv : u ≫ pullback.snd D.t a = v ≫ m := (pullback.lift_snd r y er).trans hy.symm
    let p := pullback.lift u v huv
    have ej := (D.join_t r s e).trans es
    refine ⟨ej, ?_⟩
    have em : pullback.lift (D.join r s e) x ej = p ≫ NormAction.multiply D a m hs := by
      apply pullback.hom_ext
      · simp only [p, u, v, NormAction.multiply, Category.assoc, pullback.lift_fst,
          D.pre_join, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp only [p, v, NormAction.multiply, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
    rw [em, Category.assoc, hm]
    exact (pullback.lift_fst_assoc u v huv m).trans hz

theorem unit_operator (A : AtlasAction D a π) : NormAction.unit D a ≫ A.act = 𝟙 Z := by
  have h := A.unit (𝟙 Z)
  rw [Category.id_comp] at h
  exact h.choose_spec

end AtlasAction

namespace ActionSpread
variable {I : Type} [Preorder I] {X B : Tower I} {a : ∀ i, X.obj i ⟶ D.U}
  (ha : X.Natural (Tower.const I D.U) a)

/-- The domain of the operator, as a tower. -/
abbrev arrows (D : Atlas S) {a : ∀ i, X.obj i ⟶ D.U}
    (ha : X.Natural (Tower.const I D.U) a) : Tower I :=
  Tower.pb (Tower.cartesian_const D.t).natural ha

theorem fst_natural : (arrows D ha).Natural (Tower.const I D.R)
    (fun i ↦ pullback.fst D.t (a i)) :=
  Tower.natural_pb_fst ..

theorem snd_cartesian : (arrows D ha).Cartesian X (fun i ↦ pullback.snd D.t (a i)) :=
  (Tower.cartesian_const D.t).pb_snd ha

include ha in
theorem anchor_map {i j : I} (h : i ≤ j) : X.map h ≫ a i = a j := by
  exact (ha h).trans (Category.comp_id (a j))

theorem arrows_map {i j : I} (h : i ≤ j) :
    (arrows D ha).map h = actionPullbackMap D.t (a i) (X.map h) (anchor_map ha h) := by
  apply pullback.hom_ext
  · rw [actionPullbackMap_fst]
    exact (fst_natural ha h).trans (Category.comp_id (pullback.fst D.t (a j)))
  · rw [actionPullbackMap_snd]
    exact (snd_cartesian ha).w h

/-- The unit section is natural before any law has been imposed. -/
theorem unit_natural : X.Natural (arrows D ha) (fun i ↦ NormAction.unit D (a i)) := by
  intro i j h
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, arrows_map ha h, actionPullbackMap_fst]
    simp only [NormAction.unit, pullback.lift_fst, ← Category.assoc, anchor_map ha h]
  · rw [Category.assoc, Category.assoc, (snd_cartesian ha).w h]
    simp only [NormAction.unit, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
      Category.id_comp]

variable {m : ∀ i, pullback D.t (a i) ⟶ X.obj i} (hm : (arrows D ha).Natural X m)
  (hs : ∀ i, m i ≫ a i = pullback.fst D.t (a i) ≫ D.s)

/-- Naturality on the tower of composable pairs. Its projection to the
second arrow is cartesian because the target projection is cartesian. -/
theorem multiply_natural : (Tower.pb (snd_cartesian ha).natural hm).Natural (arrows D ha)
    (fun i ↦ NormAction.multiply D (a i) (m i) (hs i)) := by
  intro i j h
  have hf := Tower.natural_pb_fst (snd_cartesian ha).natural hm
  have ht := Tower.natural_pb_snd (snd_cartesian ha).natural hm
  have hr := ((fst_natural ha).w h).trans (Category.comp_id (pullback.fst D.t (a j)))
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hr]
    simp only [NormAction.multiply, pullback.lift_fst, D.pre_join, hf.w_assoc h, ht.w_assoc h, hr]
  · rw [Category.assoc, Category.assoc, (snd_cartesian ha).w h]
    simp only [NormAction.multiply, pullback.lift_snd, pullback.lift_snd_assoc,
      ht.w_assoc h, (snd_cartesian ha).w h, Category.assoc]

variable [OrderTop I] [Stages I] [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t]
  {π : ∀ i, X.obj i ⟶ B.obj i} (hπ : X.Cartesian B π)
  (hft : ∀ i, LocallyOfFiniteType (π i))
  (ho : ∀ i, m i ≫ π i = pullback.snd D.t (a i) ≫ π i)
  (A : AtlasAction D (a ⊤) (π ⊤)) (htop : m ⊤ = A.act)

theorem arrows_good : (arrows D ha).Good :=
  (snd_cartesian ha).good_of_qcqs (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

omit [QuasiCompact D.t] [QuasiSeparated D.t] in
include hm hπ hft ho htop in
/-- The unit equation holds on a tail of the object tower. -/
theorem eventually_unit : ∀ᶠ i in stages I, NormAction.unit D (a i) ≫ m i = 𝟙 _ := by
  apply hπ.eventually_eq hft ((unit_natural ha).comp hm) (Tower.cartesian_id X).natural
  · intro i
    rw [Category.assoc, ho, Category.id_comp]
    simp only [NormAction.unit, pullback.lift_snd_assoc, Category.id_comp]
  · rw [htop, A.unit_operator]

include hm hs hπ hft ho htop in
/-- Multiplication is compared on the full tower of composable pairs, not
on closed points or on an assumed faithfully flat image. -/
theorem eventually_multiply : ∀ᶠ i in stages I,
    NormAction.multiply D (a i) (m i) (hs i) ≫ m i =
      pullback.fst (pullback.snd D.t (a i)) (m i) ≫ m i := by
  have : (arrows D ha).Good := arrows_good ha
  have hq := (snd_cartesian ha).pb_snd hm
  have : (Tower.pb (snd_cartesian ha).natural hm).Good :=
    hq.good_of_qcqs (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  apply hπ.eventually_eq hft ((multiply_natural ha hm hs).comp hm)
    ((Tower.natural_pb_fst (snd_cartesian ha).natural hm).comp hm)
  · intro i
    simp only [NormAction.multiply, Category.assoc, ho, pullback.lift_snd_assoc,
      pullback.condition_assoc]
  · have aux (l : pullback D.t (a ⊤) ⟶ X.obj ⊤) (e : l = A.act)
        (h : l ≫ a ⊤ = pullback.fst D.t (a ⊤) ≫ D.s) :
        NormAction.multiply D (a ⊤) l h ≫ l = pullback.fst (pullback.snd D.t (a ⊤)) l ≫ l := by
      subst l
      exact A.action_product
    exact aux _ htop _

variable [LocallyOfFiniteType D.p] {b : ∀ i, B.obj i ⟶ S}
  (hb : ∀ i, a i ≫ D.p = π i ≫ b i)

include hm ho htop hb in
/-- Compare over the atlas base. Only `D.p` need be locally of finite type,
not the absolute structure morphism of the atlas. -/
theorem eventually_source : ∀ᶠ i in stages I, m i ≫ a i = pullback.fst D.t (a i) ≫ D.s := by
  have : (arrows D ha).Good := arrows_good ha
  apply (Tower.cartesian_const D.p).eventually_eq (fun _ ↦ inferInstance)
    (hm.comp ha) ((fst_natural ha).comp (Tower.cartesian_const D.s).natural)
  · intro i
    change (m i ≫ a i) ≫ D.p = (pullback.fst D.t (a i) ≫ D.s) ≫ D.p
    rw [Category.assoc, Category.assoc, D.over, ← Category.assoc _ D.t,
      pullback.condition, Category.assoc, hb, ← Category.assoc, ho, Category.assoc]
  · change m ⊤ ≫ a ⊤ = pullback.fst D.t (a ⊤) ≫ D.s
    rw [htop, A.source]

include hm hπ hft ho htop hb in
/-- All equations for the *same* operator eventually hold. Pass to the
anchor tail before forming the multiplication natural transformation. -/
theorem eventually_action : ∀ᶠ i in stages I, ∃ C : AtlasAction D (a i) (π i), C.act = m i := by
  obtain ⟨i, hi, h⟩ := eventually_stages.mp (eventually_source ha hm ho A htop hb)
  apply (Tower.eventually_after hi).mpr
  have hs' : ∀ j : Tower.After hi, m j.val ≫ a j.val = pullback.fst D.t (a j.val) ≫ D.s :=
    fun j ↦ h _ j.le
  have hm' : (arrows D (ha.after hi)).Natural (X.after hi) (fun j ↦ m j.val) := hm.after hi
  have hu := (Tower.eventually_after hi).mp (eventually_unit ha hm hπ hft ho A htop)
  have hc := eventually_multiply (ha.after hi) hm' hs' (hπ.after hi)
    (fun j ↦ hft j.val) (fun j ↦ ho j.val) A htop
  filter_upwards [hu, hc] with j hj hk
  exact ⟨AtlasAction.ofDiagrams _ (ho j.val) (hs' j) hj hk, rfl⟩

include ha hπ hft hb in
/-- Start with one lift of just the operator. Extend that lift on a tail
before imposing any laws. There is no cancellation of a transition map. -/
theorem of_stage {i : I} (hi : i ≠ ⊤)
    (hl : ∃ l : pullback D.t (a i) ⟶ X.obj i,
      l ≫ π i = pullback.snd D.t (a i) ≫ π i ∧
      (arrows D ha).map le_top ≫ l = A.act ≫ X.map le_top) :
    ∀ᶠ j in stages I, ∃ C : AtlasAction D (a j) (π j),
      (A.compBase (B.map le_top)).Equivariant C (X.map le_top) := by
  have ht := (snd_cartesian ha).natural.comp hπ.natural
  obtain ⟨l, hn, ho', he⟩ := (hπ.after hi).extend_top (ht.after hi) A.act A.over hl
  have hn' : (arrows D (ha.after hi)).Natural (X.after hi) l := hn
  apply (Tower.eventually_after hi).mpr
  filter_upwards [eventually_action (ha.after hi) hn' (hπ.after hi) (fun j ↦ hft j.val)
    ho' A he (b := fun j ↦ b j.val) (fun j ↦ hb j.val)] with j hj
  obtain ⟨C, hc⟩ := hj
  have e : (arrows D ha).map (le_top (a := j.val)) ≫ C.act = A.act ≫ X.map le_top := by
    rw [hc, ← he]
    exact hn (le_top (a := j))
  rw [arrows_map ha] at e
  exact ⟨C, fun h ↦ A.projects (anchor_map ha le_top) e h⟩

omit [LocallyOfFiniteType D.p] in
include hm hπ hft ho in
/-- Two natural choices of lift agree eventually. Unlike uniqueness at a
specified stage this does not require a surjective or flat transition. -/
theorem eventually_operator_eq {n : ∀ i, pullback D.t (a i) ⟶ X.obj i}
    (hn : (arrows D ha).Natural X n)
    (hnπ : ∀ i, n i ≫ π i = pullback.snd D.t (a i) ≫ π i) (he : m ⊤ = n ⊤) :
    ∀ᶠ i in stages I, m i = n i := by
  have : (arrows D ha).Good := arrows_good ha
  exact hπ.eventually_eq hft hm hn (fun i ↦ (ho i).trans (hnπ i).symm) he

end ActionSpread

open ActionSpread

/-- A cartesian family over an arbitrary tower, with good object tower.
The apex action, not just its isomorphism class, is compared with the
result at every sufficiently late stage. -/
theorem spread_action_tower {I : Type} [Preorder I] [OrderTop I] [Stages I]
    {X B : Tower I} [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t]
    [LocallyOfFiniteType D.p] {π : ∀ i, X.obj i ⟶ B.obj i} (hπ : X.Cartesian B π)
    (hfp : ∀ i, LocallyOfFinitePresentation (π i)) {a : ∀ i, X.obj i ⟶ D.U}
    (ha : X.Natural (Tower.const I D.U) a) {b : ∀ i, B.obj i ⟶ S}
    (hb : ∀ i, a i ≫ D.p = π i ≫ b i) (A : AtlasAction D (a ⊤) (π ⊤)) :
    ∀ᶠ i in stages I, ∃ C : AtlasAction D (a i) (π i),
      (A.compBase (B.map le_top)).Equivariant C (X.map le_top) := by
  have : (arrows D ha).Good := arrows_good ha
  obtain ⟨i, hi, hl⟩ := (hπ.descends hfp ((snd_cartesian ha).natural.comp hπ.natural)
    A.act A.over).exists_stage
  exact of_stage ha hπ (fun i ↦ by have := hfp i; infer_instance) A hb hi hl

section FixedModel
variable {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  {T : Tower (WithTop I)} [T.Good] {B : Scheme.{0}} {g : ∀ i, T.obj i ⟶ B}
  (hg : T.Natural (Tower.const _ B) g)
  {Z X : Scheme.{0}} {π : Z ⟶ B} {ρ : X ⟶ T.obj ⊤} {p : X ⟶ Z}
  {a₀ : Z ⟶ D.U} {a : X ⟶ D.U}
  [QuasiCompact D.t] [QuasiSeparated D.t] [QuasiCompact π] [QuasiSeparated π]
  [LocallyOfFinitePresentation π] (sx : IsPullback p ρ π (g ⊤)) (ha : p ≫ a₀ = a)
  (A : AtlasAction D a ρ)

include hg sx ha in
/-- The operator alone spreads without a finite type condition on `D.p`.
The cartesian comparison is with the prescribed apex operator. -/
theorem spread_operator_over_base :
    ∀ᶠ i : I in atTop, ∀ {Y : Scheme.{0}} {u : Y ⟶ Z} {τ : Y ⟶ T.obj ↑i} {v : X ⟶ Y},
      IsPullback u τ π (g ↑i) → IsPullback v ρ τ (T.map le_top) → ∀ e : v ≫ u = p,
      ∃ m : pullback D.t (u ≫ a₀) ⟶ Y, m ≫ τ = pullback.snd D.t (u ≫ a₀) ≫ τ ∧
        IsPullback (actionPullbackMap D.t (u ≫ a₀) v (by rw [← Category.assoc, e, ha]))
          A.act m v := by
  have sk := (actionPullbackMap_square D.t a₀ p ha).paste_vert sx
  filter_upwards [spread_arrow_over_base hg sk sx A.act A.over] with i hi
  intro Y u τ v su sv e
  have hv : v ≫ u ≫ a₀ = a := by rw [← Category.assoc, e, ha]
  have ku := (actionPullbackMap_square D.t a₀ u rfl).paste_vert su
  have kv := (actionPullbackMap_square D.t (u ≫ a₀) v hv).paste_vert sv
  refine hi ku su kv sv ?_ e
  rw [actionPullbackMap_comp]
  subst p
  rfl

end FixedModel

/-- Change the chosen model at a fixed stage. Only the two comparison
coordinates have to agree; no surjectivity of the apex map is used. -/
theorem ActionSpread.change_model {Z X Y Y' B W V : Scheme.{0}}
    {π : Z ⟶ B} {g : W ⟶ B} {ρ : X ⟶ V} {t : V ⟶ W} {a₀ : Z ⟶ D.U} {a : X ⟶ D.U}
    {u : Y ⟶ Z} {u' : Y' ⟶ Z} {τ : Y ⟶ W} {τ' : Y' ⟶ W} {v : X ⟶ Y} {v' : X ⟶ Y'}
    (sy : IsPullback u τ π g) (sy' : IsPullback u' τ' π g)
    (e : v ≫ u = v' ≫ u') (h : v ≫ τ = ρ ≫ t) (h' : v' ≫ τ' = ρ ≫ t)
    {A : AtlasAction D a ρ} {C : AtlasAction D (u ≫ a₀) τ}
    (hc : (A.compBase t).Equivariant C v) :
    ∃ C' : AtlasAction D (u' ≫ a₀) τ', (A.compBase t).Equivariant C' v' := by
  obtain ⟨z, hz, hz'⟩ := sy.exists_lift u' τ' sy'.w
  have sz : IsPullback z τ' τ (𝟙 W) := by
    apply IsPullback.of_right _ (by rw [hz', Category.comp_id]) sy
    rw [hz, Category.id_comp]
    exact sy'
  have ev : v' ≫ z = v := sy.hom_ext (by rw [Category.assoc, hz, e])
    (by rw [Category.assoc, hz', h', h])
  rw [show u' ≫ a₀ = z ≫ u ≫ a₀ by rw [← Category.assoc, hz]]
  refine ⟨C.baseChange sz, ?_⟩
  intro P r x y k
  apply (C.carries_baseChange_iff sz).mpr
  constructor
  · rw [Category.assoc, Category.assoc, ev]
    exact hc k
  · rw [Category.assoc, Category.assoc, h', ← Category.assoc, (A.ends k).2.2, Category.assoc]

/-- Spread the action on an arbitrary specified geometric pullback of a
fixed anchored model. The same bound works for every compatible choice of
stage pullback and comparison. There is deliberately no stage uniqueness. -/
theorem spread_action_over_base {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {T : Tower (WithTop I)} [T.Good] {B : Scheme.{0}} {g : ∀ i, T.obj i ⟶ B}
    (hg : T.Natural (Tower.const _ B) g)
    {Z X : Scheme.{0}} {π : Z ⟶ B} {ρ : X ⟶ T.obj ⊤} {p : X ⟶ Z}
    {a₀ : Z ⟶ D.U} {a : X ⟶ D.U} {b : B ⟶ S}
    [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
    [QuasiCompact π] [QuasiSeparated π] [LocallyOfFinitePresentation π]
    (hb : a₀ ≫ D.p = π ≫ b) (sx : IsPullback p ρ π (g ⊤)) (ha : p ≫ a₀ = a)
    (A : AtlasAction D a ρ) :
    ∀ᶠ i : I in atTop, ∀ {Y : Scheme.{0}} {u : Y ⟶ Z} {τ : Y ⟶ T.obj ↑i} {v : X ⟶ Y},
      IsPullback u τ π (g ↑i) → v ≫ τ = ρ ≫ T.map le_top → v ≫ u = p →
      ∃ C : AtlasAction D (u ≫ a₀) τ, (A.compBase (T.map le_top)).Equivariant C v := by
  subst a
  -- Keep X itself at the apex, so no identification up to automorphism occurs.
  let W : WithTop I → Scheme.{0} := WithTop.recTopCoe (C := fun _ ↦ Scheme.{0}) X
    (fun i ↦ pullback π (g ↑i))
  let u : ∀ j, W j ⟶ Z := WithTop.recTopCoe (C := fun j ↦ W j ⟶ Z) p
    (fun i ↦ pullback.fst π (g ↑i))
  let τ : ∀ j, W j ⟶ T.obj j := WithTop.recTopCoe (C := fun j ↦ W j ⟶ T.obj j) ρ
    (fun i ↦ pullback.snd π (g ↑i))
  have sq : ∀ j, IsPullback (u j) (τ j) π (g j) := by
    intro j
    cases j using WithTop.recTopCoe with
    | top => exact sx
    | coe i => exact IsPullback.of_hasPullback π (g ↑i)
  let hc := Tower.cartesian_const (I := WithTop I) π
  let F := Tower.ofPullback hc.natural hg sq
  have hu : F.Natural (Tower.const _ Z) u := Tower.ofPullback_fst ..
  have hτ : F.Cartesian T τ := hc.ofPullback hg sq
  have : F.Good := hτ.good_of_qcqs
    (fun j ↦ MorphismProperty.of_isPullback (P := @QuasiCompact) (sq j) inferInstance)
    (fun j ↦ MorphismProperty.of_isPullback (P := @QuasiSeparated) (sq j) inferInstance)
  have hft : ∀ j, LocallyOfFiniteType (τ j) := fun j ↦
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (sq j) inferInstance
  have hα : F.Natural (Tower.const _ D.U) (fun j ↦ u j ≫ a₀) :=
    hu.comp (Tower.cartesian_const a₀).natural
  have hβ : ∀ j, (u j ≫ a₀) ≫ D.p = τ j ≫ g j ≫ b := by
    intro j
    rw [Category.assoc, hb, (sq j).w_assoc]
  have hu' (j : WithTop I) : F.map le_top ≫ u j = p :=
    (hu le_top).trans (Category.comp_id p)
  obtain ⟨i, hi⟩ := (spread_operator_over_base hg sx (a₀ := a₀) rfl A).exists
  obtain ⟨l, hl, sl⟩ := hi (sq ↑i) (hτ le_top) (hu' ↑i)
  let A' : AtlasAction D (u ⊤ ≫ a₀) (τ ⊤) := A
  have htail := of_stage hα hτ hft A' (b := fun j ↦ g j ≫ b) hβ
    (i := (i : WithTop I)) WithTop.coe_ne_top
    ⟨l, hl, by rw [arrows_map]; exact sl.w⟩
  filter_upwards [tendsto_coe_stages.eventually htail] with j hj
  obtain ⟨C, hC⟩ := hj
  intro Y u' τ' v sy hv e
  exact change_model (sq ↑j) sy ((hu' ↑j).trans e.symm) (hτ.w le_top) hv hC

#print axioms AtlasAction.ofDiagrams
#print axioms ActionSpread.eventually_source
#print axioms ActionSpread.eventually_unit
#print axioms ActionSpread.eventually_multiply
#print axioms ActionSpread.eventually_action
#print axioms ActionSpread.eventually_operator_eq
#print axioms spread_action_tower
#print axioms spread_operator_over_base
#print axioms spread_action_over_base

end
end Positive.Whole
