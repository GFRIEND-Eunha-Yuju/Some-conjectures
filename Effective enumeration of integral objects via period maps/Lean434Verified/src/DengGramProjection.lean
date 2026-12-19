import DengGramImage
import DengGradeWindow

/-! # The block metric and the adjacent filtration metric

The two maps out of a step have the same kernel at nonfinal indices.
At the last index the block projection is an isomorphism, so the next
step must be accounted for separately.  Compare the orthogonal images
in the common lattice space, without identifying quotient Hilbert spaces.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

open scoped InnerProductSpace
open Positive.Active
namespace Positive.Active.SelectedFrame.SectionModel.WindowSource
open Deng Deng.AlgebraicBlocks Deng.GradedFrame Deng.SatSingular.GramTransition
open Higgs.Plucker.GeneralSNC.Descent
set_option autoImplicit false

section Transport
variable {Z : SchFT ℂ} {A B C : ModSh.{0,0,0} (HolSheaf Z.ratPt)}

private abbrev Onto (A B : ModSh.{0,0,0} (HolSheaf Z.ratPt)) :=
  { f : A.Hom B // ∀ x, Surjective (f x) }

private def target (e : B = C) (g : Onto A C) : Onto A B := by
  unfold Onto
  rw [e]
  exact g

private def source (e : A = B) (g : Onto B C) : Onto A C := by
  unfold Onto
  rw [e]
  exact g

private def ident (A : ModSh.{0,0,0} (HolSheaf Z.ratPt)) : Onto A A :=
  ⟨ModSh.Hom.id _, fun _ ↦ surjective_id⟩

private theorem target_source (e : A = B) (g : Onto B C) (z : Z.ratPt) (v : B z) :
    (source e g).1 z ((target e (ident B)).1 z v) = g.1 z v := by
  subst A
  rfl

private theorem source_injective (e : A = B) (z : Z.ratPt) :
    Injective ((source e (ident B)).1 z) := by
  subst A
  exact injective_id

private theorem cancel_target {M : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {P Q R : M.Sub} (a : P ≤ R) (b : Q ≤ R) (h : P = Q)
    (e : A = subquotient a) (d : A = subquotient b) (z : Z.ratPt) (v : R.mod z) :
    (source d (ident _)).1 z ((target e ⟨GradedFrame.project a,
        (ModSh.Sub.inclusion a).range.mkQ_surjective⟩).1 z v) = GradedFrame.project b z v := by
  subst Q
  subst A
  rfl
end Transport

section Window
variable {Z : SchFT ℂ} {m : ℕ} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    (P : ℤ → B.Sub) (q : ∀ p, P (p+1) ≤ P p) (t : ℤ)
    (a : ∀ i : Fin (m+1), P (t + (i.succ.val : ℤ)) ≤ P (t + (i.castSucc.val : ℤ)))
    (N : AnalyticFlag.Nested (fun i : Fin (m+2) ↦ P (t + (i.val : ℤ))) a)
    (e : ∀ i : Fin (m+1), N.flag.block i.castSucc = subquotient (q (t + (i.val : ℤ))))
local notation "π₀" => N.flag.blockProjection
local notation "f₀" => data P q t a N e

/-- Even with the two dependent transports in the window construction,
the composite on a filtration step is exactly the original quotient. -/
theorem data_project (i : Fin (m+2)) (z : Z.ratPt) (v : N.flag.step i z) :
    (f₀ i).1 z ((π₀ i).1 z v) = GradedFrame.project (q (t + (i.val : ℤ))) z v := by
  cases i using Fin.lastCases with
  | last =>
    simp only [data, AnalyticFlag.blockProjection, Fin.lastCases_last]
    exact target_source (N.flag.block_last)
      ⟨GradedFrame.project (q _), (ModSh.Sub.inclusion (q _)).range.mkQ_surjective⟩ z v
  | cast i =>
    have h : P (t + (i.succ.val : ℤ)) = P (t + (i.val : ℤ) + 1) := by
      rw [Fin.val_succ, Nat.cast_succ, add_assoc]
    simp only [data, AnalyticFlag.blockProjection, Fin.lastCases_castSucc]
    exact cancel_target (a i) (q (t + (i.val : ℤ))) h (N.block i) (e i) z v

/-- Below the top the source change is a transport, not a further quotient. -/
theorem data_injective_cast (i : Fin (m+1)) (z : Z.ratPt) :
    Injective ((f₀ i.castSucc).1 z) := by
  simp only [data, Fin.lastCases_castSucc]
  exact source_injective (e i) z

/-- At the last index only the next stalk, not the last line, must vanish. -/
theorem data_injective_last (z : Z.ratPt)
    (hz : P (t + ((Fin.last (m+1)).val : ℤ) + 1) z = ⊥) :
    Injective ((f₀ (Fin.last (m+1))).1 z) := by
  intro u v huv
  obtain ⟨s,rfl⟩ := (π₀ (Fin.last (m+1))).2 z u
  obtain ⟨r,rfl⟩ := (π₀ (Fin.last (m+1))).2 z v
  rw [data_project, data_project, GradedFrame.project_eq_iff, hz, Submodule.mem_bot,
    sub_eq_zero] at huv
  exact congrArg ((π₀ (Fin.last (m+1))).1 z) (Subtype.ext huv)
end Window

section Comparison
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (S : System D k)
    {A B C : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (u : A.Hom S.bundle)
    (p : A.Hom B) (hp : ∀ z, Surjective (p z))
    (r : A.Hom C) (hr : ∀ z, Surjective (r z)) (f : B.Hom C) (z : Off D)

/-- The kernel description of the Gram relation space is invariant under
an injective change of quotient at the one stalk being evaluated. -/
private theorem read_comp (hf : Injective (f z.val))
    (h : ∀ a, f z.val (p z.val a) = r z.val a) (v : B z.val) :
    (quotientRead S u p hp z v).val = (quotientRead S u r hr z (f z.val v)).val := by
  have hk : (p z.val).ker = (r z.val).ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← h, ← map_zero (f z.val), hf.eq_iff]
  have he : relations S u p z = relations S u r z := by
    unfold relations
    rw [hk]
  obtain ⟨a,rfl⟩ := hp z.val v
  rw [h, quotientRead_apply, quotientRead_apply, he]
end Comparison

section Metric
variable {Z : SchFT ℂ} {m k : ℕ} {D : Set Z.X} (S : System D k)
    (P : ℤ → S.bundle.Sub) (q : ∀ p, P (p+1) ≤ P p) (t : ℤ)
    (a : ∀ i : Fin (m+1), P (t + (i.succ.val : ℤ)) ≤ P (t + (i.castSucc.val : ℤ)))
    (N : AnalyticFlag.Nested (fun i : Fin (m+2) ↦ P (t + (Fin.val i : ℤ))) a)
    (e : ∀ i : Fin (m+1), N.flag.block i.castSucc = subquotient (q (t + (Fin.val i : ℤ))))
local notation "f₀" => data P q t a N e
local notation "π₀" => N.flag.blockProjection
local notation "readBlock₀" i:max => quotientRead S (N.embedStep i) (π₀ i).1 (π₀ i).2
local notation "readGrade₁" i:max => quotientRead S (ModSh.Sub.subtype (P (t + (Fin.val i : ℤ))))
  (GradedFrame.project (q (t + (Fin.val i : ℤ)))) (ModSh.Sub.mkQ_surjective (ModSh.Hom.range (ModSh.Sub.inclusion (q (t + (Fin.val i : ℤ))))))

/-- Comparison in the fixed ambient Euclidean space.  The extra stalk
condition is relevant only for the last block. -/
theorem blockRead_val (i : Fin (m+2)) (z : Off D)
    (h : i = Fin.last (m+1) → P (t + (Fin.val i : ℤ) + 1) z.val = ⊥)
    (v : N.flag.block i z.val) :
    ((readBlock₀ i) z v).val = ((readGrade₁ i) z ((f₀ i).1 z.val v)).val := by
  have hinj : Injective ((f₀ i).1 z.val) := by
    cases i using Fin.lastCases with
    | last => exact data_injective_last P q t a N e z.val (h rfl)
    | cast i => exact data_injective_cast P q t a N e i z.val
  exact read_comp S (N.embedStep i) (π₀ i).1 (π₀ i).2
    (GradedFrame.project (q (t + (i.val : ℤ))))
    (ModSh.Sub.inclusion (q (t + (i.val : ℤ)))).range.mkQ_surjective (f₀ i).1 z hinj
    (data_project P q t a N e i z.val) v

/-- The terminal block and the genuine adjacent quotient give the same
Hermitian pairing after precomposition by the window source map. -/
theorem blockRead_inner (i : Fin (m+2)) (z : Off D)
    (h : i = Fin.last (m+1) → P (t + (Fin.val i : ℤ) + 1) z.val = ⊥)
    (v w : N.flag.block i z.val) :
    inner ℂ ((readBlock₀ i) z v) ((readBlock₀ i) z w) =
      inner ℂ ((readGrade₁ i) z ((f₀ i).1 z.val v)) ((readGrade₁ i) z ((f₀ i).1 z.val w)) := by
  change inner ℂ ((readBlock₀ i) z v).val ((readBlock₀ i) z w).val =
    inner ℂ ((readGrade₁ i) z ((f₀ i).1 z.val v)).val ((readGrade₁ i) z ((f₀ i).1 z.val w)).val
  rw [blockRead_val S P q t a N e i z h v, blockRead_val S P q t a N e i z h w]

/-- Hermitian form of a stalk quotient, before specializing the base. -/
abbrev quotientGram {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (S : System D k)
    {A B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (u : A.Hom S.bundle)
    (p : A.Hom B) (hp : ∀ z, Surjective (p z)) (z : Off D) (v w : B z.val) : ℂ :=
  inner ℂ (quotientRead S u p hp z v) (quotientRead S u p hp z w)

/-- The two Gram functions below are kept separate so that the change
of source remains explicit even on the actual weight window. -/
def blockGram (i : Fin (m+2)) (z : Off D) (v w : N.flag.block i z.val) : ℂ :=
  quotientGram S (N.embedStep i) (π₀ i).1 (π₀ i).2 z v w

def adjacentGram (p : ℤ) (z : Off D) (v w : subquotient (q p) z.val) : ℂ :=
  quotientGram S (P p).subtype (GradedFrame.project (q p))
    (ModSh.Sub.inclusion (q p)).range.mkQ_surjective z v w

/-- Pull a form on the genuine graded quotient back along a morphism of
stalks. Keeping the block argument abstract avoids reducing a chosen atlas. -/
def pullGram {Z : SchFT ℂ} {A B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    (f : A.Hom B) (x : Z.ratPt) (g : B x → B x → ℂ) : A x → A x → ℂ :=
  fun v w ↦ g (f x v) (f x w)

theorem gram_eq (i : Fin (m+2)) (z : Off D)
    (h : i = Fin.last (m+1) → P (t + (Fin.val i : ℤ) + 1) z.val = ⊥)
    : blockGram S P t a N i z = pullGram (f₀ i).1 z.val
        (adjacentGram S P q (t + (Fin.val i : ℤ)) z) :=
  funext fun v ↦ funext fun w ↦ blockRead_inner S P q t a N e i z h v w
end Metric

end Positive.Active.SelectedFrame.SectionModel.WindowSource

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
open Deng.SatSingular.GramTransition
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 70000
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit false
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒮" => X.r.generalSystem h X.T.B
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "q₁" => X.r.generalFlag_succ h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "N₁" => X.weightData h j hb ht
local notation "T₁" => AnalyticFlag.Nested.flag N₁
local notation "f₁" => X.weightSource h j hb ht
local notation "blG" => WindowSource.blockGram (𝒮) (𝒫) j (X.weight_le h j) (N₁)
local notation "adG" => WindowSource.adjacentGram (𝒮) (𝒫) (q₁)

/-- Comparison on a genuine filtration block. No extra condition below the top. -/
theorem weightBlock_inner (i : Fin (l+2)) (z : Off Δ)
    (hu : i = Fin.last (l+1) → (𝒫) (j + (Fin.val i : ℤ) + 1) z.val = ⊥)
    : blG i z = WindowSource.pullGram (f₁ i) z.val (adG (j + (Fin.val i : ℤ)) z) := by
  delta weightSource weightSourceData weightFlag generalGrade generalWeightBundle
  exact WindowSource.gram_eq (m := l) (Z := Z₁) (D := Δ) (𝒮) (𝒫) (q₁) j (X.weight_le h j) (N₁)
    (X.weight_block h j hb ht) i z hu

/-- An actual nonfinal block needs no hypothesis about the filtration above
 the window. Apply congrFun twice to recover the value on a pair. -/
theorem weightBlock_inner_of_ne_last (i : Fin (l+2)) (hi : i ≠ Fin.last (l+1)) (z : Off Δ) :
    blG i z = WindowSource.pullGram (f₁ i) z.val (adG (j + (i.val : ℤ)) z) :=
  X.weightBlock_inner h j hb ht i z (fun he ↦ (hi he).elim)

local notation "last₁" => Fin.last (l+1)
local notation "upper₁" => j + (Fin.val (last₁) : ℤ) + 1
local notation "𝒞" => X.r.generalChart h X.T.B

include hb ht in
/-- One rank-zero test suffices above the top line: the rank bound there
is already supplied by the window, and the sheet is connected. -/
theorem weight_above_last_zero (h0 : ∃ x, (𝒞 x).m.rankAtCenter (upper₁) = 0)
    (y : (Z₁).ratPt) : (𝒫) (upper₁) y = ⊥ := by
  have := ret_ratPt_connected (Z₁)
  have hf (x : (Z₁).ratPt) : ((𝒫) (upper₁)).mod.FreeAt x
      (Fin ((𝒞 x).m.rankAtCenter (upper₁))) :=
    X.r.generalFlag_freeAt h X.T.B _ x (X.weight_upper h j hb ht (last₁) x)
  obtain ⟨x,hx⟩ := h0
  have hy : (𝒞 y).m.rankAtCenter (upper₁) = 0 :=
    ((rank_locally_constant hf).apply_eq_of_preconnectedSpace y x).trans hx
  obtain ⟨c⟩ := ((hf y).reindex (finCongr hy)).exists_basis
  refine bot_unique fun v hv ↦ ?_
  have he : (⟨v,hv⟩ : ((𝒫) (upper₁)).mod y) = 0 :=
    c.repr.injective (Finsupp.ext fun i ↦ Fin.elim0 i)
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val he

/-- A single zero-rank test above the final line excludes a plateau. -/
theorem weightBlock_inner_last (h0 : ∃ x, (𝒞 x).m.rankAtCenter (upper₁) = 0) (z : Off Δ) :
    blG (last₁) z = WindowSource.pullGram (f₁ (last₁)) z.val
      (adG (j + (Fin.val (last₁) : ℤ)) z) :=
  X.weightBlock_inner h j hb ht (last₁) z (fun _ ↦ X.weight_above_last_zero h j hb ht h0 z.val)

#print axioms WindowSource.data_project
#print axioms WindowSource.data_injective_cast
#print axioms WindowSource.data_injective_last
#print axioms WindowSource.blockRead_val
#print axioms WindowSource.blockRead_inner
#print axioms WindowSource.gram_eq
#print axioms weightBlock_inner
#print axioms weightBlock_inner_of_ne_last
#print axioms weight_above_last_zero
#print axioms weightBlock_inner_last

end Positive.Active.SelectedFrame.SectionModel
end
