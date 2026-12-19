import WholeSpreadAction

/-! # Eventual equivariance of a map of atlas towers

Compare the two composites on the source arrow tower. If the actions have
only been chosen at a finite stage, compare there after precomposition, then
use the cartesian square of the target to recover the full equality later.
No transition needs to be surjective, and no stage lift is assumed unique.
-/

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole.ActionSpread

variable {S : Scheme.{0}} {D : Atlas S} {I : Type} [Preorder I] {X Y B : Tower I}
  {a : ∀ i, X.obj i ⟶ D.U} {b : ∀ i, Y.obj i ⟶ D.U} {q : ∀ i, X.obj i ⟶ Y.obj i}
  (ha : X.Natural (Tower.const I D.U) a) (hb : Y.Natural (Tower.const I D.U) b)
  (hq : X.Natural Y q) (e : ∀ i, q i ≫ b i = a i)

include hq in
/-- The given map of objects induces a map of the two arrow towers. -/
theorem arrows_natural_of_map : (arrows D ha).Natural (arrows D hb)
    (fun i ↦ actionPullbackMap D.t (b i) (q i) (e i)) := by
  intro i j hij
  apply pullback.hom_ext
  · simp only [arrows_map, Category.assoc, actionPullbackMap_fst]
  · simp only [arrows_map, Category.assoc, actionPullbackMap_snd,
      actionPullbackMap_snd_assoc, hq.w hij]

variable {π : ∀ i, X.obj i ⟶ B.obj i} {ρ : ∀ i, Y.obj i ⟶ B.obj i}
  (w : ∀ i, q i ≫ ρ i = π i)

include w in
private theorem operator_over {i : I} {m : pullback D.t (a i) ⟶ X.obj i}
    {n : pullback D.t (b i) ⟶ Y.obj i}
    (hm : m ≫ π i = pullback.snd D.t (a i) ≫ π i)
    (hn : n ≫ ρ i = pullback.snd D.t (b i) ≫ ρ i) :
    (actionPullbackMap D.t (b i) (q i) (e i) ≫ n) ≫ ρ i = (m ≫ q i) ≫ ρ i := by
  rw [Category.assoc, hn, actionPullbackMap_snd_assoc, Category.assoc, w, hm]

include ha hb hq in
/-- Compare a later square after projection to the chosen stage. -/
private theorem projected_eq_iff {i j : I} (hij : i ≤ j)
    {Ai : AtlasAction D (a i) (π i)} {Ci : AtlasAction D (b i) (ρ i)}
    {Aj : AtlasAction D (a j) (π j)} {Cj : AtlasAction D (b j) (ρ j)}
    (hx : (Aj.compBase (B.map hij)).Equivariant Ai (X.map hij))
    (hy : (Cj.compBase (B.map hij)).Equivariant Ci (Y.map hij)) :
    (arrows D ha).map hij ≫ actionPullbackMap D.t (b i) (q i) (e i) ≫ Ci.act =
      (arrows D ha).map hij ≫ Ai.act ≫ q i ↔
    (actionPullbackMap D.t (b j) (q j) (e j) ≫ Cj.act) ≫ Y.map hij =
      (Aj.act ≫ q j) ≫ Y.map hij := by
  have hx' : (arrows D ha).map hij ≫ Ai.act = Aj.act ≫ X.map hij := by
    rw [arrows_map]; exact hx.operator (anchor_map ha hij)
  have hy' : (arrows D hb).map hij ≫ Ci.act = Cj.act ≫ Y.map hij := by
    rw [arrows_map]; exact hy.operator (anchor_map hb hij)
  rw [(arrows_natural_of_map ha hb hq e).w_assoc hij, hy', ← Category.assoc _ Ai.act, hx']
  simp only [Category.assoc, hq.w hij]

variable [OrderTop I] [Stages I] [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t]
  (hρ : Y.Cartesian B ρ) (hft : ∀ i, LocallyOfFiniteType (ρ i))

include hq w hρ hft in
/-- Compare natural operators even before the action laws are known at each
stage. Only the target structure map needs to be locally of finite type. -/
theorem eventually_equivariant_operator
    {m : ∀ i, pullback D.t (a i) ⟶ X.obj i} {n : ∀ i, pullback D.t (b i) ⟶ Y.obj i}
    (hm : (arrows D ha).Natural X m) (hn : (arrows D hb).Natural Y n)
    (hom : ∀ i, m i ≫ π i = pullback.snd D.t (a i) ≫ π i)
    (hon : ∀ i, n i ≫ ρ i = pullback.snd D.t (b i) ≫ ρ i)
    (htop : actionPullbackMap D.t (b ⊤) (q ⊤) (e ⊤) ≫ n ⊤ = m ⊤ ≫ q ⊤) :
    ∀ᶠ i in stages I, actionPullbackMap D.t (b i) (q i) (e i) ≫ n i = m i ≫ q i := by
  have : (arrows D ha).Good := arrows_good ha
  exact hρ.eventually_eq hft ((arrows_natural_of_map ha hb hq e).comp hn) (hm.comp hq)
    (fun i ↦ operator_over e w (hom i) (hon i)) htop

include hq e w hρ hft in
/-- Equivariance at the apex of two natural action families holds eventually
on all scheme-valued tests. No cartesian hypothesis on the source is needed. -/
theorem eventually_equivariant (A : ∀ i, AtlasAction D (a i) (π i))
    (C : ∀ i, AtlasAction D (b i) (ρ i))
    (hm : (arrows D ha).Natural X (fun i ↦ (A i).act))
    (hn : (arrows D hb).Natural Y (fun i ↦ (C i).act))
    (htop : (A ⊤).Equivariant (C ⊤) (q ⊤)) :
    ∀ᶠ i in stages I, (A i).Equivariant (C i) (q i) := by
  filter_upwards [eventually_equivariant_operator ha hb hq e w hρ hft hm hn
    (fun i ↦ (A i).over) (fun i ↦ (C i).over) (htop.operator (e ⊤))] with i he
  intro P r x y h
  exact (A i).projects (e i) he h

variable {A : AtlasAction D (a ⊤) (π ⊤)} {C : AtlasAction D (b ⊤) (ρ ⊤)}

include ha hb hq e w hρ in
/-- Fix any pair of lifts at one stage. All later pairs compatible with
these choices are eventually equivariant, with one bound for all such pairs. -/
theorem eventually_equivariant_of_stage {i : I} (hi : i ≠ ⊤) [LocallyOfFiniteType (ρ i)]
    (htop : A.Equivariant C (q ⊤))
    {Ai : AtlasAction D (a i) (π i)} {Ci : AtlasAction D (b i) (ρ i)}
    (hx : (A.compBase (B.map le_top)).Equivariant Ai (X.map le_top))
    (hy : (C.compBase (B.map le_top)).Equivariant Ci (Y.map le_top)) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j,
      ∀ {Aj : AtlasAction D (a j) (π j)} {Cj : AtlasAction D (b j) (ρ j)},
        (Aj.compBase (B.map hij)).Equivariant Ai (X.map hij) →
        (Cj.compBase (B.map hij)).Equivariant Ci (Y.map hij) → Aj.Equivariant Cj (q j) := by
  have : (arrows D ha).Good := arrows_good ha
  have ht := (projected_eq_iff ha hb hq e le_top hx hy).mpr
    (congrArg (· ≫ Y.map (le_top (a := i))) (htop.operator (e ⊤)))
  filter_upwards [(arrows D ha).eventually_map_eq hi (ρ i)
    (operator_over e w Ai.over Ci.over) ht] with j hj
  obtain ⟨hij, h⟩ := hj
  refine ⟨hij, ?_⟩
  intro Aj Cj hx' hy' P r x y k
  have he := (hρ hij).hom_ext ((projected_eq_iff ha hb hq e hij hx' hy').mp h)
    (operator_over e w Aj.over Cj.over)
  exact Aj.projects (e j) he k

omit [Stages I] [X.Good] [QuasiCompact D.t] [QuasiSeparated D.t] in
include ha in
/-- Base change of a chosen lift still compares with the specified apex. -/
private theorem compatible_baseChange (hπ : X.Cartesian B π) {i j : I} (hij : i ≤ j)
    {Ai : AtlasAction D (a i) (π i)}
    (hx : (A.compBase (B.map le_top)).Equivariant Ai (X.map le_top)) :
    ∃ Aj : AtlasAction D (a j) (π j),
      (A.compBase (B.map le_top)).Equivariant Aj (X.map le_top) ∧
      (Aj.compBase (B.map hij)).Equivariant Ai (X.map hij) := by
  rw [← anchor_map ha hij]
  refine ⟨Ai.baseChange (hπ hij), ?_, Ai.baseChange_equivariant (hπ hij)⟩
  intro P r x y h
  apply (Ai.carries_baseChange_iff (hπ hij)).mpr
  constructor
  · simp only [Category.assoc, X.map_comp]
    exact hx h
  · rw [Category.assoc, Category.assoc, hπ.w, ← Category.assoc, (A.ends h).2.2, Category.assoc]

include ha hb hq e w hρ hft in
/-- Combine two independent conclusions of `spread_action_tower`. We select
one stage in the intersection, compare there, and pull those particular
choices forward. Arbitrary unrelated choices need not agree at a stage. -/
theorem eventually_equivariant_of_exists (hπ : X.Cartesian B π) (htop : A.Equivariant C (q ⊤))
    (hx : ∀ᶠ i in stages I, ∃ Ai : AtlasAction D (a i) (π i),
      (A.compBase (B.map le_top)).Equivariant Ai (X.map le_top))
    (hy : ∀ᶠ i in stages I, ∃ Ci : AtlasAction D (b i) (ρ i),
      (C.compBase (B.map le_top)).Equivariant Ci (Y.map le_top)) :
    ∀ᶠ j in stages I, ∃ (Aj : AtlasAction D (a j) (π j)) (Cj : AtlasAction D (b j) (ρ j)),
      (A.compBase (B.map le_top)).Equivariant Aj (X.map le_top) ∧
      (C.compBase (B.map le_top)).Equivariant Cj (Y.map le_top) ∧ Aj.Equivariant Cj (q j) := by
  obtain ⟨i, hi, ⟨Ai, hAi⟩, ⟨Ci, hCi⟩⟩ := (hx.and hy).exists_stage
  have := hft i
  filter_upwards [eventually_equivariant_of_stage ha hb hq e w hρ hi htop hAi hCi] with j hj
  obtain ⟨hij, he⟩ := hj
  obtain ⟨Aj, hxj, hxji⟩ := compatible_baseChange ha hπ hij hAi
  obtain ⟨Cj, hyj, hyji⟩ := compatible_baseChange hb hρ hij hCi
  exact ⟨Aj, Cj, hxj, hyj, he hxji hyji⟩

#print axioms arrows_natural_of_map
#print axioms eventually_equivariant_operator
#print axioms eventually_equivariant
#print axioms eventually_equivariant_of_stage
#print axioms eventually_equivariant_of_exists

end Positive.Whole.ActionSpread
