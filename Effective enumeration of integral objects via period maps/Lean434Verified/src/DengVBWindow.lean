import DengWindowBoundary
import DengWindowSquare
import DengGradeActive

/-! # Algebraization on the actual finite weight window

The projection from the last step to its grade is kept in the comparison.
A large jump is the only place where a line-generation test is needed. The
models and their maps do not require a metric marking of the last line.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct
open Deng.BlockRead

namespace VBWindow
variable {Y : SchFT ℂ} {m : ℕ} (T : AnalyticFlag Y m)
local notation "φ" => Y.π.anHolMap cxPt

section Models
variable [IsProjective Y.π] [Smooth Y.π]

/-- The top is the given holomorphic line. The construction is independent of
both the divisor of the differential and any later choice of marking. -/
def model (ha : T.Ambient) : ∀ i, Realization (T.block i) :=
  Fin.lastCases (motive := fun i ↦ Realization (T.block i))
    ((holLine T.top).transport (by rw [T.block_last]; exact T.identify))
    (fun i ↦ (Classical.choice ((presentation_iff_lineSpan (T.block_vb i)).mpr
      (T.block_span ha i))).realize (T.block_vb i))

theorem model_last (ha : T.Ambient) :
    (model T ha (Fin.last (m+1))).alg = (AnalyticLine.algebraize Y T.top).choose.toMod := by
  rw [model,Fin.lastCases_last]
  rfl

/-- Reverse the filtration using GAGA for the two end terms of each genuine
short exact sequence. No lifting or vanishing for its middle term is assumed. -/
theorem ambient_iff : T.Ambient ↔ ∀ i : Fin (m+1), ∀ x, lineSpan (T.block i.castSucc) x = ⊤ := by
  refine ⟨T.block_span,fun h ↦ ?_⟩
  have step (i : Fin (m+2)) : Nonempty (Realization (T.step i)) := by
    induction i using Fin.reverseInduction with
    | last => exact ⟨(holLine T.top).transport T.identify⟩
    | cast i ih =>
      obtain ⟨A⟩ := ih
      have hg := h i
      rw [T.block_cast] at hg
      obtain ⟨P⟩ := (presentation_iff_lineSpan (T.grade_vb i)).mpr hg
      have he : ModSh.ShortExact (T.inc i) (T.inc i).range.mkQ := by
        refine ⟨T.injective i,fun x ↦ ?_,(T.inc i).range.mkQ_surjective⟩
        rw [LinearMap.exact_iff,← ModSh.Hom.ker_stalk,ModSh.Sub.ker_mkQ,ModSh.Hom.range_stalk]
      obtain ⟨_,hs⟩ := extension_generated A (P.realize (T.grade_vb i)) he
      obtain ⟨Q⟩ := presentation_of_generated (T.step_vb i.castSucc) hs
      exact ⟨Q.realize (T.step_vb _)⟩
  obtain ⟨B⟩ := step 0
  exact analytic_span B.vb.fp B.bc

/-- A rank-zero or rank-one stalk anywhere suffices for its whole block.
At a larger jump only the generation of the actual quotient is tested. -/
theorem jumps_iff [PreconnectedSpace Y.ratPt]
    (G : Fin (m+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt)) (e : ∀ i, T.block i.castSucc = G i)
    (ρ : Fin (m+1) → Y.ratPt → ℕ)
    (hf : ∀ i x, (T.block i.castSucc).FreeAt x (Fin (ρ i x))) :
    T.Ambient ↔ ∀ i x, 1 < ρ i x → lineSpan (G i) x = ⊤ := by
  rw [ambient_iff]
  constructor
  · intro h i x _
    rw [← e i]
    exact h i x
  intro h i x
  by_cases hρ : 1 < ρ i x
  · rw [e i]
    exact h i x hρ
  obtain ⟨A⟩ := (Built.of_small (hf i) ⟨x,not_lt.mp hρ⟩).model
  exact analytic_span A.vb.fp A.bc x

/-- An intrinsic necessity result: even models unrelated to `model` force
this generation condition. No arrow, coherence presentation or marking is input. -/
theorem models_iff : Nonempty (∀ i, Realization (T.block i)) ↔ T.Ambient := by
  refine ⟨?_,fun ha ↦ ⟨model T ha⟩⟩
  rintro ⟨A⟩
  exact (ambient_iff T).mpr fun i ↦ analytic_span (A i.castSucc).vb.fp (A i.castSucc).bc

def Big {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {P : Fin (m+2) → M.Sub}
    (a : ∀ i : Fin (m+1), P i.succ ≤ P i.castSucc) (ρ : Fin (m+1) → Y.ratPt → ℕ) : Prop :=
  ∀ i x, 1 < ρ i x → lineSpan (subquotient (a i)) x = ⊤

theorem jumps_nested [PreconnectedSpace Y.ratPt] {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {P : Fin (m+2) → M.Sub} {a : ∀ i : Fin (m+1), P i.succ ≤ P i.castSucc}
    (U : AnalyticFlag.Nested P a) (ρ : Fin (m+1) → Y.ratPt → ℕ)
    (hf : ∀ i x, (subquotient (a i)).FreeAt x (Fin (ρ i x))) :
    U.flag.Ambient ↔ Big a ρ := by
  unfold Big
  refine jumps_iff U.flag (fun i ↦ subquotient (a i)) U.block ρ ?_
  intro i x
  rw [U.block]
  exact hf i x

/-- Reusing the marked descent route does not replace any of the models. -/
theorem model_grading {D : Set Y.X} (ha : T.Ambient) (θ : T.Arrows D) :
    (T.grading ha θ).models = model T ha := rfl
end Models

section Arrows
variable {D E : Set Y.X} (A : ∀ i, Realization (T.block i))
local notation "K" => logCotangent Y.π D

/-- Algebraic maps on the fixed models, without changing the models as the
boundary or the differential varies. -/
abbrev Maps (D : Set Y.X) := ∀ i : Fin (m+1),
  (A i.succ).alg.Hom ((A i.castSucc).alg.tensor (logCotangent Y.π D))

def compare (D : Set Y.X) (f : Maps T A D) (i : Fin (m+1)) :
    (T.block i.succ).Hom ((T.block i.castSucc).tensor ((φ).pullMod (logCotangent Y.π D))) :=
  (A i.succ).bc.baseChange ((A i.castSucc).u.tensor ((φ).unitMod (logCotangent Y.π D))) (f i)

theorem compare_injective (hd : SNC Y.π D) : Injective (compare T A D) := by
  intro f g he
  funext i
  have hv := logCotangent_vb hd
  have hu := tensor_bc (A i.castSucc).vb hv (A i.castSucc).bc ((φ).isBC_unitMod K)
  exact ((A i.succ).hom ((A i.castSucc).vb.tensor hv) _ hu).1 (congrFun he i)

/-- Logarithmic GAGA on the fixed blocks. -/
def descend (hd : SNC Y.π D) (θ : T.Arrows D) : Maps T A D := fun i ↦
  (LocalArrow.descend (A i.succ) (A i.castSucc) (logCotangent_vb hd) (θ i)).exists.choose

theorem compare_descend (hd : SNC Y.π D) (θ : T.Arrows D) (i : Fin (m+1)) :
    compare T A D (descend T A hd θ) i = (θ i).glue :=
  (LocalArrow.descend (A i.succ) (A i.castSucc) (logCotangent_vb hd) (θ i)).exists.choose_spec

/-- The arrows used by `AnalyticGrading.descend` in the marked construction
are the same as those obtained by direct descent on the fixed VB models. -/
theorem grading_maps [IsProjective Y.π] [Smooth Y.π] (ha : T.Ambient) (θ : T.Arrows D)
    (hd : SNC Y.π D) :
    (T.grading ha θ).arrow (logCotangent_vb hd) = descend T (model T ha) hd θ := rfl

/-- Compare a *candidate* algebraic system with the actual maps between
quotients, not with a chosen realization of the assembled analytic system. -/
theorem eq_iff (hd : SNC Y.π D) (θ : T.Arrows D)
    {W : Fin (m+1) → Type} (t : ∀ i, W i) (he : ∀ i, HEq (θ i).glue (t i)) (f : Maps T A D) :
    f = descend T A hd θ ↔ ∀ i, HEq (compare T A D f i) (t i) := by
  constructor
  · rintro rfl i
    rw [compare_descend]
    exact he i
  intro h
  refine compare_injective T A hd (funext fun i ↦ ?_)
  rw [compare_descend]
  exact eq_of_heq ((h i).trans (he i).symm)

set_option backward.isDefEq.respectTransparency true

private theorem cancel {P Q R : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (u : Q.Hom R) (hu : ∀ x, Injective (u x))
    {f g : P.Hom Q} (h : u.comp f = u.comp g) : f = g :=
  ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦ hu x
    (congrArg (fun w ↦ w.stalk x v) h))

/-- A lift to the smaller divisor is determined already by its comparison
in the full logarithmic target. In particular the particular local lifts used
to produce a factorization are immaterial. -/
theorem eq_iff_full (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (θ : T.Arrows D) (η : T.Arrows E)
    (hs : ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (θ i).glue = (η i).glue)
    (f : Maps T A D) : f = descend T A hd θ ↔
      ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (compare T A D f i) = (η i).glue := by
  have eq (i : Fin (m+1)) : (activeTensor s (T.block i.castSucc)).comp
      (compare T A D (descend T A hd θ) i) = (η i).glue :=
    (congrArg (activeTensor s (T.block i.castSucc)).comp (compare_descend T A hd θ i)).trans (hs i)
  constructor
  · intro e
    subst f
    exact eq
  intro h
  refine compare_injective T A hd (funext fun i ↦ ?_)
  exact cancel (activeTensor s (T.block i.castSucc))
    (activeTensor_injective s hd he (T.block i.castSucc) (T.block_vb i)) ((h i).trans (eq i).symm)

/-- On the full window, the only test for descent is a stalk-image test
at boundary points where the smaller and larger boundary germs differ. -/
def AtOmitted (s : D ⊆ E) (η : T.Arrows E) : Prop :=
  ∀ (i : Fin (m+1)) (x : Y.ratPt), x.val.support ∈ E → ¬ (D =ᶠ[𝓝 x.val.support] E) →
    ∀ v, (η i).glue x v ∈ LinearMap.range (activeTensor s (T.block i.castSucc) x)

theorem in_range (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (η : T.Arrows E) (hr : AtOmitted T s η) (i : Fin (m+1)) :
    (η i).glue.range ≤ (activeTensor s (T.block i.castSucc)).range := by
  apply ((η i).glue.range_le_iff _).mpr
  intro x v
  by_cases hx : x.val.support ∈ E
  · by_cases h : D =ᶠ[𝓝 x.val.support] E
    · exact activeTensor_surjective_of_eventuallyEq s hd he _ x h _
    exact hr i x hx h v
  exact activeTensor_surjective s hd he _ x hx _

def restrict (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (η : T.Arrows E) (hr : AtOmitted T s η) : T.Arrows D := fun i ↦
  (η i).factor _ (activeTensor_injective s hd he _ (T.block_vb i))
    (in_range T s hd he η hr i)

theorem restrict_eq (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (η : T.Arrows E) (hr : AtOmitted T s η) (i : Fin (m+1)) :
    (activeTensor s (T.block i.castSucc)).comp (restrict T s hd he η hr i).glue = (η i).glue :=
  (η i).factor_glue _ (activeTensor_injective s hd he _ (T.block_vb i))
    (in_range T s hd he η hr i)

theorem active_iff (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E) (η : T.Arrows E) :
    (∃! f : Maps T A D, ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp
      (compare T A D f i) = (η i).glue) ↔ AtOmitted T s η := by
  constructor
  · rintro ⟨f,hf,_⟩ i x _ _ v
    exact ⟨_,congrArg (fun w ↦ w.stalk x v) (hf i)⟩
  intro hr
  let θ := restrict T s hd he η hr
  have h := eq_iff_full T A s hd he θ η (restrict_eq T s hd he η hr)
  exact ⟨descend T A hd θ,(h _).mp rfl,fun f hf ↦ (h f).mpr hf⟩

/-- Fixed models, and a *single* algebraic family for the smaller boundary.
The comparison is checked only after inclusion into the full logarithmic bundle. -/
def Matches (s : D ⊆ E) (η : T.Arrows E) (f : Maps T A D) : Prop :=
  ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (compare T A D f i) = (η i).glue

/-- Enlarge the logarithmic target on the algebraic side, keeping all
models fixed. This is the map of the identity of the two pairs. -/
def enlarge (s : D ⊆ E) (f : Maps T A D) : Maps T A E := fun i ↦
  ((ModSh.Hom.id (A i.castSucc).alg).tensor (activeToFullAlg s)).comp (f i)

private theorem tensor_unit (s : D ⊆ E) {M : ModSh.{0,0,0} Y.X.𝒪}
    {P : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (u : ModSh.Map φ M P) (x : Y.ratPt)
    (v : M x.val.support ⊗[Y.X.𝒪 x.val.support] logCotangent Y.π D x.val.support) :
    (u.tensor ((φ).unitMod (logCotangent Y.π E))) x
      (((ModSh.Hom.id M).tensor (activeToFullAlg s)) x.val.support v) =
    activeTensor s P x ((u.tensor ((φ).unitMod (logCotangent Y.π D))) x v) := by
  induction v with
  | add a b ha hb => erw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    refine (ModSh.Map.tensor_tmul u ((φ).unitMod (logCotangent Y.π E)) x a
      (activeToFullAlg s x.val.support b)).trans ?_
    refine Eq.trans ?_ (congrArg (activeTensor s P x)
      (ModSh.Map.tensor_tmul u ((φ).unitMod (logCotangent Y.π D)) x a b)).symm
    exact congrArg (fun t ↦ u x a ⊗ₜ[(HolSheaf Y.ratPt) x] t) (activeToFull_unit s x b).symm

theorem compare_enlarge (s : D ⊆ E) (f : Maps T A D) (i : Fin (m+1)) :
    compare T A E (enlarge T A s f) i =
      (activeTensor s (T.block i.castSucc)).comp (compare T A D f i) := by
  apply (A i.succ).bc.ext_hom
  intro x z
  unfold compare enlarge
  rw [ModSh.Hom.comp_stalk, LinearMap.comp_apply, (A i.succ).bc.baseChange_apply,
    (A i.succ).bc.baseChange_apply]
  exact tensor_unit s (A i.castSucc).u x (f i x.val.support z)

theorem enlarge_iff (s : D ⊆ E) (he : SNC Y.π E) (η : T.Arrows E) (f : Maps T A D) :
    enlarge T A s f = descend T A he η ↔ Matches T A s η f := by
  rw [← (compare_injective T A he).eq_iff, funext_iff]
  exact forall_congr' fun i ↦ by rw [compare_enlarge, compare_descend]

/-- Any choice of VB models works. For the actual window, the square is
provided by the constructed analytic differential, not an extra hypothesis. -/
theorem unique (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (θ : T.Arrows D) (η : T.Arrows E)
    (hs : ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (θ i).glue = (η i).glue) :
    ∃! f : Maps T A D, Matches T A s η f := by
  have h := eq_iff_full T A s hd he θ η hs
  exact ⟨descend T A hd θ,(h _).mp rfl,fun f hf ↦ (h f).mpr hf⟩

/-- In the presence of the analytic square, the algebraization of *all*
blocks and all adjacent active arrows costs exactly ambient line generation. -/
theorem system_iff [IsProjective Y.π] [Smooth Y.π] (s : D ⊆ E)
    (hd : SNC Y.π D) (he : SNC Y.π E) (θ : T.Arrows D) (η : T.Arrows E)
    (hs : ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (θ i).glue = (η i).glue) :
    (∃ B : ∀ i, Realization (T.block i), ∃! f : Maps T B D, Matches T B s η f) ↔ T.Ambient := by
  refine ⟨fun ⟨B,_⟩ ↦ (models_iff T).mp ⟨B⟩,fun ha ↦ ?_⟩
  exact ⟨model T ha,unique T (model T ha) s hd he θ η hs⟩

/-- Comparison to the raw quotient family (before retargeting). -/
theorem raw_iff (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (θ : T.Arrows D) (η : T.Arrows E)
    (hs : ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (θ i).glue = (η i).glue)
    {W : Fin (m+1) → Type} (t : ∀ i, W i) (ht : ∀ i, HEq (η i).glue (t i)) (f : Maps T A D) :
    f = descend T A hd θ ↔ ∀ i : Fin (m+1),
      HEq ((activeTensor s (T.block i.castSucc)).comp (compare T A D f i)) (t i) := by
  rw [eq_iff_full T A s hd he θ η hs]
  exact forall_congr' fun i ↦ ⟨fun e ↦ (heq_of_eq e).trans (ht i),
    fun e ↦ eq_of_heq (e.trans (ht i).symm)⟩
end Arrows

section Grades
set_option backward.isDefEq.respectTransparency true
variable (A : ∀ i, Realization (T.block i)) (R S : Fin (m+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (src : ∀ i : Fin (m+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (m+1), T.block i.castSucc = S i) {D E : Set Y.X}

def fromGrades (hd : SNC Y.π D) (t : Consecutive.Maps (Z := Y) (n := m) R S D) : Maps T A D :=
  descend T A hd (Consecutive.assemble (Z := Y) (n := m) R S D T src dst t)

theorem fromGrades_iff (hd : SNC Y.π D) (t : Consecutive.Maps (Z := Y) (n := m) R S D) (f : Maps T A D) :
    f = fromGrades T A R S src dst hd t ↔ ∀ i : Fin (m+1),
      HEq (compare T A D f i) ((t i).glue.comp (src i)) :=
  eq_iff T A hd (Consecutive.assemble (Z := Y) (n := m) R S D T src dst t)
    (fun i ↦ (t i).glue.comp (src i)) (Consecutive.assemble_glue (Z := Y) (n := m) R S D T src dst t) f

/-- Algebraization detects equality on the original quotients. Surjectivity
is only needed to reflect equality after precomposition, not to descend. -/
theorem fromGrades_eq_iff (hs : ∀ i x, Surjective (src i x)) (hd : SNC Y.π D)
    (t u : Consecutive.Maps (Z := Y) (n := m) R S D) :
    fromGrades T A R S src dst hd t = fromGrades T A R S src dst hd u ↔
      ∀ i, (t i).glue = (u i).glue := by
  have ht := (fromGrades_iff T A R S src dst hd t _).mp rfl
  rw [fromGrades_iff]
  constructor
  · intro h i
    have e := eq_of_heq ((ht i).symm.trans (h i))
    refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦ ?_)
    obtain ⟨a,rfl⟩ := hs i x v
    exact congrArg (fun w ↦ w.stalk x a) e
  · intro h i
    rw [← h i]
    exact ht i

theorem fromFull_iff (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (u : Consecutive.Maps (Z := Y) (n := m) R S E) :
    (∃! f : Maps T A D, ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp
      (compare T A D f i) = (Consecutive.assemble (Z := Y) (n := m) R S E T src dst u i).glue) ↔
      AtOmitted T s (Consecutive.assemble (Z := Y) (n := m) R S E T src dst u) :=
  active_iff T A s hd he (Consecutive.assemble (Z := Y) (n := m) R S E T src dst u)

theorem fromLift_iff (s : D ⊆ E) (hd : SNC Y.π D) (he : SNC Y.π E)
    (u : Consecutive.Maps (Z := Y) (n := m) R S E) (t : Consecutive.Maps (Z := Y) (n := m) R S D)
    (hs : ∀ i, (activeTensor s (S i)).comp (t i).glue = (u i).glue) (f : Maps T A D) :
    f = fromGrades T A R S src dst hd t ↔ ∀ i : Fin (m+1),
      (activeTensor s (T.block i.castSucc)).comp (compare T A D f i) =
        (Consecutive.assemble (Z := Y) (n := m) R S E T src dst u i).glue :=
  eq_iff_full T A s hd he (Consecutive.assemble (Z := Y) (n := m) R S D T src dst t)
    (Consecutive.assemble (Z := Y) (n := m) R S E T src dst u) (Consecutive.assemble_square (Z := Y) (n := m) s R S T src dst u t hs) f
end Grades

section Charts
variable {Z : SchFT ℂ} {D Δ : Set Z.X}
local notation "Ω" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π Δ)

/-- A differential constructed simultaneously at the two boundaries. -/
structure Pair (s : D ⊆ Δ) (P B : ModSh.{0,0,0} (HolSheaf Z.ratPt)) where
  full : LocalArrow P (B.tensor Ω)
  active : ActiveLift (Y := Z) (P := P) (B := B) s full

end Charts

section Differential
set_option backward.isDefEq.respectTransparency true
variable {D E : Set Y.X} (s : D ⊆ E)

/-- A square of analytic arrows on the actual blocks. -/
structure Square (s : D ⊆ E) where
  full : T.Arrows E
  active : T.Arrows D
  comm : ∀ i : Fin (m+1), (activeTensor s (T.block i.castSucc)).comp (active i).glue = (full i).glue

variable (R S : Fin (m+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (src : ∀ i : Fin (m+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (m+1), T.block i.castSucc = S i)
    (u : ∀ i, Pair (Z := Y) s (R i) (S i))

def ofPairs : Square T s where
  full := Consecutive.assemble (Z := Y) (n := m) R S E T src dst (fun i ↦ (u i).full)
  active := Consecutive.assemble (Z := Y) (n := m) R S D T src dst (fun i ↦ (u i).active.small)
  comm := Consecutive.assemble_square (Z := Y) (n := m) s R S T src dst
    (fun i ↦ (u i).full) (fun i ↦ (u i).active.small) (fun i ↦ (u i).active.lift)

/-- This equality still sees the original map at the very top. -/
theorem ofPairs_glue (i : Fin (m+1)) : HEq ((ofPairs T s R S src dst u).full i).glue
    ((u i).full.glue.comp (src i)) :=
  Consecutive.assemble_glue (Z := Y) (n := m) R S E T src dst (fun i ↦ (u i).full) i

local notation "q" => ofPairs T s R S src dst u

theorem ofPairs_iff (A : ∀ i, Realization (T.block i)) (hd : SNC Y.π D) (he : SNC Y.π E)
    (f : Maps T A D) : f = descend T A hd (q).active ↔ ∀ i : Fin (m+1),
      HEq ((activeTensor s (T.block i.castSucc)).comp (compare T A D f i))
        ((u i).full.glue.comp (src i)) :=
  raw_iff T A s hd he (q).active (q).full (q).comm (fun i ↦ (u i).full.glue.comp (src i))
    (ofPairs_glue T s R S src dst u) f
end Differential
end VBWindow

attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "K₁" => logCotangent X.T.B.Z.π D₁
local notation "φ₁" => X.T.B.Z.π.anHolMap cxPt

set_option maxHeartbeats 340000
set_option maxRecDepth 4096
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "𝒢" => X.r.generalGrade h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ
local notation "k₀" => Module.finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)

/-- Only the first occurrence of each proper rank at a boundary centre needs
an estimate. The test is allowed to vary from one centre to another. -/
def DropBounds : Prop := ∀ (i : Fin (l+2)) (x : (Z₁).ratPt), x.val.support ∈ Δ₁ →
    (∀ k : Fin (l+2), k < i → (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) <
      (𝒞 x).m.rankAtCenter (j + (k.val : ℤ))) →
    0 < (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) → (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) < k₀ →
      (𝒞 x).RankBound (j + (i.val : ℤ))

theorem weightBounds_of_drops (hd : X.DropBounds h j) : X.WeightBounds h j := by
  intro i x hx
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hp hn
    by_cases he : ∀ k : Fin (l+2), k < i → (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) <
        (𝒞 x).m.rankAtCenter (j + (k.val : ℤ))
    · exact hd i x hx he hp hn
    push Not at he
    obtain ⟨k,hk,hle⟩ := he
    have eq := le_antisymm hle ((𝒞 x).rankAtCenter_anti
      (add_le_add_right (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hk.le)) j))
    exact (𝒞 x).rankBound_of_plateau eq (ih k hk (eq.symm ▸ hp) (eq.symm ▸ hn))

/-- There is no condition on a plateau or a line jump. This is on the
adjacent quotient of the actual steps, before any choice of algebraic bundle. -/
def LargeJumps : Prop := VBWindow.Big (Y := (Z₁)) (m := l)
  (P := fun i : Fin (l+2) ↦ X.r.generalFlag h X.T.B (j + (i.val : ℤ)))
  (X.weight_le h j) (X.weightJump h j)

set_option backward.isDefEq.respectTransparency true

theorem weight_ambient_iff_large : (T₀).Ambient ↔ X.LargeJumps h j := by
  have := ret_ratPt_connected (Z₁)
  have e := VBWindow.jumps_nested (X.weightData h j hb ht) (X.weightJump h j)
    (fun i x ↦ (X.weight_minor_free h j hb i x).2)
  exact e

theorem weight_models_iff : Nonempty (∀ i, Realization ((T₀).block i)) ↔ X.LargeJumps h j :=
  (VBWindow.models_iff (T₀)).trans (X.weight_ambient_iff_large h j hb ht)

include hb ht in
theorem largeJumps_of_small (hs : ∀ i, ∃ x, X.weightJump h j i x ≤ 1) :
    X.LargeJumps h j := by
  exact (X.weight_ambient_iff_large h j hb ht).mp (X.weight_ambient_of_small h j hb ht hs)

section Charts
variable (p : ℤ) (hu : ∀ x : X.T.B.Z.ratPt, (X.r.generalChart h X.T.B x).RankBound (p+1))
    (hl : ∀ x : X.T.B.Z.ratPt, (X.r.generalChart h X.T.B x).RankBound p)
    (hd : ∀ x : X.T.B.Z.ratPt, (X.r.generalChart h X.T.B x).RankBound (p-1))

/-- Use the actual quotient arrow and its lift on the same log frames. -/
def vbPair : VBWindow.Pair (Z := Z₁) X.windowSubset ((𝒢) p) ((𝒢) (p-1)) :=
  ⟨X.r.gradeArrow h X.T.B p hu hl hd, X.r.gradeActive h X.T.B p hu hl hd⟩
end Charts

local notation "R₁" => fun i : Fin (l+1) ↦ X.r.generalGrade h X.T.B (j + (Fin.val (Fin.succ i) : ℤ))
local notation "S₁" => fun i : Fin (l+1) ↦ X.r.generalGrade h X.T.B (j + (Fin.val (Fin.succ i) : ℤ) - 1)
local notation "σ₁" => X.srcFamily h j hb ht
local notation "τ₁" => X.weight_target h j hb ht

def windowVBPair (i : Fin (l+1)) : VBWindow.Pair (Z := Z₁) X.windowSubset ((R₁) i) ((S₁) i) :=
  X.vbPair h (j + (i.succ.val : ℤ)) (X.weight_upper h j hb ht i.succ)
    (X.weight_bound h j hb i.succ) (X.weight_lower h j hb i)

/-- Construct the two analytic systems without asking for any arrows, lifts,
charts, compatibility witnesses or divisibility assumptions. -/
def windowVBSquare : VBWindow.Square (T₀) X.windowSubset :=
  VBWindow.ofPairs (Y := Z₁) (m := l) (T₀) X.windowSubset (R₁) (S₁) (σ₁) (τ₁)
    (X.windowVBPair h j hb ht)

local notation "q₀" => X.windowVBSquare h j hb ht
local notation "θ₀" => VBWindow.Square.active (q₀)
local notation "η₀" => VBWindow.Square.full (q₀)

/-- Existence of models with the unique arrows identified in the full
logarithmic target is equivalent to generation at large jumps alone. -/
theorem windowVB_system_iff :
    (∃ B : ∀ i, Realization ((T₀).block i), ∃! f : VBWindow.Maps (T₀) B D₁,
      VBWindow.Matches (T₀) B X.windowSubset (η₀) f) ↔ X.LargeJumps h j :=
  (VBWindow.system_iff (T₀) X.windowSubset X.T.B.active_snc X.windowSNC (θ₀) (η₀)
    (q₀).comm).trans (X.weight_ambient_iff_large h j hb ht)

section Realize
variable (hg : X.LargeJumps h j)
local notation "ha₀" => Iff.mpr (X.weight_ambient_iff_large h j hb ht) hg

/-- Fix the algebraic VB models once for both logarithmic boundaries. -/
def windowVB : ∀ i, Realization ((T₀).block i) :=
  VBWindow.model (T₀) (ha₀)

local notation "A₀" => X.windowVB h j hb ht hg

theorem windowVB_last : ((A₀) (Fin.last (l+1))).alg =
    (AnalyticLine.algebraize (Z₁) (T₀).top).choose.toMod :=
  VBWindow.model_last (T₀) (ha₀)

/-- Algebraize each family of consecutive quotient maps for an arbitrary SNC
boundary on these fixed models. -/
def windowVBMaps {D : Set X.T.B.Z.X} := VBWindow.fromGrades (D := D) (Y := X.T.B.Z) (m := l)
  (T₀) (A₀) (R₁) (S₁) (σ₁) (τ₁)

/- Infer each specialized statement from the generic theorem: unfolding the
concrete quotient sheaves during a second type comparison is very expensive. -/
local notation "mapCmp₀" d:max => VBWindow.fromGrades_iff (D := d) (Y := Z₁) (m := l)
  (T₀) (A₀) (R₁) (S₁) (σ₁) (τ₁)
local notation "gradeEq₀" d:max => VBWindow.fromGrades_eq_iff (D := d) (Y := Z₁) (m := l)
  (T₀) (A₀) (R₁) (S₁) (σ₁) (τ₁) (fun i x ↦ X.weightSource_onto h j hb ht (Fin.succ i) x)
local notation "fullCmp₀" => VBWindow.fromFull_iff (Y := Z₁) (m := l)
  (T₀) (A₀) (R₁) (S₁) (σ₁) (τ₁) X.windowSubset X.T.B.active_snc X.windowSNC
local notation "liftCmp₀" => VBWindow.fromLift_iff (Y := Z₁) (m := l)
  (T₀) (A₀) (R₁) (S₁) (σ₁) (τ₁) X.windowSubset X.T.B.active_snc X.windowSNC

/-- The comparison is to the original quotient maps precomposed with
`srcFamily`; in particular it uses the projection at the last index. -/
theorem windowVBMaps_iff {D : Set X.T.B.Z.X} : type_of% (mapCmp₀ D) := mapCmp₀ D

/-- Two quotient differentials algebraize to the same family if and only if
all original glued maps agree, including the one out of the top quotient. -/
theorem windowVBMaps_eq_iff {D : Set X.T.B.Z.X} : type_of% (gradeEq₀ D) := gradeEq₀ D

/-- For arbitrary full-boundary maps, testing the missing germs suffices. -/
theorem windowVB_active_iff : type_of% (fullCmp₀) := fullCmp₀

theorem windowVBLift_iff : type_of% (liftCmp₀) := liftCmp₀

/-- The genuine maps for the chosen divisor on the fixed VB models. -/
def windowVBActive : VBWindow.Maps (T₀) (A₀) D₁ :=
  VBWindow.descend (T₀) (A₀) X.T.B.active_snc (θ₀)

def windowVBFull : VBWindow.Maps (T₀) (A₀) Δ₁ :=
  VBWindow.descend (T₀) (A₀) X.windowSNC (η₀)

local notation "f₀" => X.windowVBActive h j hb ht hg
local notation "f₁" => X.windowVBFull h j hb ht hg

theorem windowVBActive_iff (f : VBWindow.Maps (T₀) (A₀) D₁) :
    f = (f₀) ↔ VBWindow.Matches (T₀) (A₀) X.windowSubset (η₀) f :=
  VBWindow.eq_iff_full (T₀) (A₀) X.windowSubset X.T.B.active_snc X.windowSNC (θ₀) (η₀) (q₀).comm f

/-- The active differential is the unique *algebraic* factorization of
its full counterpart through the canonical map of logarithmic forms. -/
theorem windowVB_factor_iff (f : VBWindow.Maps (T₀) (A₀) D₁) :
    VBWindow.enlarge (T₀) (A₀) X.windowSubset f = (f₁) ↔ f = (f₀) :=
  (VBWindow.enlarge_iff (T₀) (A₀) X.windowSubset X.windowSNC (η₀) f).trans
    (X.windowVBActive_iff h j hb ht hg f).symm

theorem windowVB_comm (i : Fin (l+1)) :
    (activeTensor X.windowSubset ((T₀).block i.castSucc)).comp (VBWindow.compare (T₀) (A₀) D₁ (f₀) i) =
      VBWindow.compare (T₀) (A₀) Δ₁ (f₁) i :=
  (((X.windowVBActive_iff h j hb ht hg (f₀)).mp rfl) i).trans
    (VBWindow.compare_descend (T₀) (A₀) X.windowSNC (η₀) i).symm

local notation "rawCmp₀" => VBWindow.ofPairs_iff (Y := Z₁) (m := l) (T₀) X.windowSubset
  (R₁) (S₁) (σ₁) (τ₁) (X.windowVBPair h j hb ht) (A₀) X.T.B.active_snc X.windowSNC

/-- Compare to the actual full differential before retargeting the quotients. -/
theorem windowVB_raw_iff : type_of% (rawCmp₀) := rawCmp₀

section Marking
variable (hm : LowerFrames X.T.B.boundary.divisor (X.r.griffithsLine h X.T.B ^ n)
  (X.r.resolvedWeight h X.W X.T.B ^ n) (X.weightFlag h j hb ht).top)

/-- Only at this point is a comparison with the Griffiths metric used. -/
def windowVBBlocks (hm : LowerFrames D₁ (X.r.griffithsLine h X.T.B ^ n)
    (X.r.resolvedWeight h X.W X.T.B ^ n) (T₀).top) :
    Σ B : X.MarkedGrading h n, X.BlockComparison h ((T₀).grading (ha₀) (θ₀)) B :=
  X.weightBlocks h j hb ht (ha₀) (θ₀) hm

local notation "B₀" => X.windowVBBlocks h j hb ht hg hm

theorem windowVBBlocks_models (i : Fin (l+2)) : (B₀).1.Q i = ((A₀) i).alg := rfl

/-- Endpoint for this window. The test is on exactly the preceding models
and arrows, not an unspecified algebraic grading. -/
theorem target_of_windowVB (hn : 0 < n) (hu : UpperPower h X.W n X.D)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : Model V) (test : (B₀).1.LocalTest hu (B₀).2 M) : Whole.HypothesisCut.OpenTarget X.T.A :=
  X.target_of_weight h j hb ht (ha₀) (θ₀) hm hn hu M test
end Marking
end Realize
#print axioms VBWindow.ambient_iff
#print axioms VBWindow.jumps_nested
#print axioms VBWindow.models_iff
#print axioms VBWindow.model_grading
#print axioms VBWindow.compare_descend
#print axioms VBWindow.eq_iff_full
#print axioms VBWindow.active_iff
#print axioms VBWindow.system_iff
#print axioms VBWindow.raw_iff
#print axioms weightBounds_of_drops
#print axioms weight_ambient_iff_large
#print axioms weight_models_iff
#print axioms largeJumps_of_small
#print axioms vbPair
#print axioms windowVBPair
#print axioms windowVBSquare
#print axioms windowVB_system_iff
#print axioms windowVBActive
#print axioms windowVBFull
#print axioms windowVBActive_iff
#print axioms VBWindow.compare_enlarge
#print axioms VBWindow.enlarge_iff
#print axioms windowVB_factor_iff
#print axioms windowVB_comm
#print axioms windowVB_raw_iff
#print axioms windowVBBlocks
#print axioms windowVBBlocks_models
#print axioms VBWindow.grading_maps
#print axioms target_of_windowVB
#print axioms windowVB
#print axioms windowVB_last
#print axioms windowVBMaps
#print axioms windowVBMaps_iff
#print axioms VBWindow.fromGrades_eq_iff
#print axioms windowVBMaps_eq_iff
#print axioms windowVB_active_iff
#print axioms windowVBLift_iff
end Positive.Active.SelectedFrame.SectionModel
end
