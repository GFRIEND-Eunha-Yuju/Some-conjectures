import DengWindowFull
import DengRankMixed

/-! # Effective weights of the actual centralizer window

The Tate shift makes the filtration effective; it does not turn its highest
piece into a line. At the largest possible shift an endomorphism factors
through the lowest quotient and lands in the highest step. The chart takes
the intersection with the commutant, *not* the whole Hom space.
-/
noncomputable section
open Filter Topology Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Twelve.PeriodFrames
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration PathGeneration.LocalSystem TransportAdapter OrderComparison
open Bridge434.Jac OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open Bridge434.Cech Higgs.Plucker Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
open PolyDisc PureFrameTate

namespace WindowWeights
section Grading
variable {B : Type} [AddCommGroup B] [Module ℂ B] (A : HodgeGrading ℂ B)

/-- At a vacant weight the actual two filtration steps coincide. -/
theorem step_eq_next {p : ℤ} (hp : A.piece p = ⊥) : A.step p = A.step (p+1) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (A.step_antitone (by omega))
  rcases eq_or_lt_of_le hi with rfl|hlt
  · rw [hp]; exact bot_le
  · exact A.piece_le_step (by omega)

/-- The last supported piece, not a successive quotient of a chosen truncation. -/
theorem step_eq_last {p : ℤ} (ha : ∀ q, p < q → A.piece q = ⊥) : A.step p = A.piece p := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (A.piece_le_step le_rfl)
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact le_rfl
  · rw [ha i hlt]; exact bot_le

theorem above_last {p q : ℤ} (ha : ∀ i, p < i → A.piece i = ⊥) (hq : p < q) : A.step q = ⊥ := by
  exact bot_unique (iSup₂_le fun i hi ↦ (ha i (hq.trans_le hi)).le)

/-- No lower truncation isolates a line if the actual highest piece has
multiplicity at least two. -/
theorem no_line [FiniteDimensional ℂ B] {p : ℤ} (ha : ∀ i, p < i → A.piece i = ⊥)
    (hm : 1 < finrank ℂ (A.piece p)) (q : ℤ) : finrank ℂ (A.step q) ≠ 1 := by
  rcases le_or_gt q p with hq|hq
  · exact (hm.trans_le (Submodule.finrank_mono (A.piece_le_step hq))).ne'
  · rw [above_last A ha hq, finrank_bot]; decide

/-- The dimension lost in one step is exactly the homogeneous multiplicity. -/
theorem rank_step [FiniteDimensional ℂ B] (p : ℤ) :
    finrank ℂ (A.step p) = finrank ℂ (A.piece p) + finrank ℂ (A.step (p+1)) := by
  have hs : A.piece p ⊔ A.step (p+1) = A.step p := by
    refine le_antisymm (sup_le (A.piece_le_step le_rfl) (A.step_antitone (by omega))) ?_
    refine iSup₂_le fun i hi ↦ ?_
    rcases eq_or_lt_of_le hi with rfl|hl
    · exact le_sup_left
    · exact le_sup_of_le_right (A.piece_le_step (by omega))
  have hi : A.piece p ⊓ A.step (p+1) = ⊥ := by
    refine bot_unique fun w hw ↦ ?_
    have hz := A.proj_below (show p < p+1 by omega) (x := w) hw.2
    rw [A.proj_piece _ _ _ hw.1, ite_eq_left rfl] at hz
    exact hz
  have he := Submodule.finrank_sup_add_finrank_inf_eq (A.piece p) (A.step (p+1))
  rwa [hs,hi,finrank_bot,add_zero] at he

/-- Move to the last position on the same plateau, not to the first position
of a possibly empty truncation. -/
theorem next_supported {p t : ℤ} (ht : A.step t = ⊥) (hp : A.step p ≠ ⊥) :
    ∃ q, p ≤ q ∧ A.piece q ≠ ⊥ ∧ A.step q = A.step p := by
  suffices ∀ n : ℕ, ∀ k : ℤ, t ≤ k+n → A.step k ≠ ⊥ →
      ∃ q, k ≤ q ∧ A.piece q ≠ ⊥ ∧ A.step q = A.step k from
    this (t-p).toNat p (by omega) hp
  intro n
  induction n with
  | zero =>
    intro k hk hn
    exact (hn (bot_unique ((A.step_antitone (by omega : t ≤ k)).trans ht.le))).elim
  | succ n ih =>
    intro k hk hn
    by_cases h : A.piece k = ⊥
    · have he := step_eq_next A h
      obtain ⟨q,hq,hg,hf⟩ := ih (k+1) (by omega) (he ▸ hn)
      exact ⟨q,by omega,hg,hf.trans he.symm⟩
    · exact ⟨k,le_rfl,h,rfl⟩

/-- A one-dimensional tail may end on a plateau. Locate its unique occupied
weight without assuming that the model bounds are sharp. -/
theorem last_of_line [FiniteDimensional ℂ B] {p t : ℤ} (ht : A.step t = ⊥)
    (hl : finrank ℂ (A.step p) = 1) :
    ∃ q, p ≤ q ∧ A.step q = A.step p ∧ A.step (q+1) = ⊥ ∧ finrank ℂ (A.piece q) = 1 := by
  obtain ⟨q,hq,hg,he⟩ := next_supported A ht
    (show A.step p ≠ ⊥ by intro e; rw [e,finrank_bot] at hl; contradiction)
  have hr := rank_step A q
  rw [he,hl] at hr
  have hne : finrank ℂ (A.piece q) ≠ 0 := fun e ↦ hg (Submodule.finrank_eq_zero.mp e)
  exact ⟨q,hq,he,Submodule.finrank_eq_zero.mp (by omega),by omega⟩
end Grading

section Edge
variable {V : Type} [AddCommGroup V] [Module ℂ V] (U T : Submodule ℂ V)

/-- Inflate a map from the bottom quotient to the top subspace to an operator. -/
def edge : ((V ⧸ U) →ₗ[ℂ] T) →ₗ[ℂ] Module.End ℂ V where
  toFun f := T.subtype.comp (f.comp U.mkQ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem edge_injective : Function.Injective (edge U T) := by
  intro f g h
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  exact Subtype.ext (LinearMap.congr_fun h v)

theorem mem_edge (f : Module.End ℂ V) : f ∈ (edge U T).range ↔
    (∀ v, f v ∈ T) ∧ (∀ v ∈ U, f v = 0) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨fun v ↦ (g (U.mkQ v)).property, fun v hv ↦ ?_⟩
    change (g (U.mkQ v)).val = 0
    have e : U.mkQ v = 0 := (LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hv))
    rw [e, map_zero]; rfl
  · rintro ⟨ht,hu⟩
    let g := f.codRestrict T ht
    have hg : U ≤ g.ker := fun v hv ↦ LinearMap.mem_ker.mpr (Subtype.ext (hu v hv))
    exact ⟨U.liftQ g hg, LinearMap.ext fun _ ↦ rfl⟩

theorem edge_rank [FiniteDimensional ℂ V] :
    finrank ℂ (edge U T).range = finrank ℂ (V ⧸ U) * finrank ℂ T := by
  rw [LinearMap.finrank_range_of_inj (edge_injective U T), Module.finrank_linearMap]

/-- The chart fixers only need to act by the same character on the two ends.
There is no restriction on their action on intermediate grades. -/
theorem edge_commutes {S : Set (Module.End ℂ V)}
    (hs : ∀ g ∈ S, ∃ c : ℂ, (∀ v, g v - c • v ∈ U) ∧ (∀ v ∈ T, g v = c • v)) :
    (edge U T).range ≤ commutant S := by
  intro f hf g hg
  obtain ⟨ht,hu⟩ := (mem_edge U T f).mp hf
  obtain ⟨c,ha,hb⟩ := hs g hg
  apply LinearMap.ext
  intro v
  have e := hu _ (ha v)
  rw [map_sub,map_smul,sub_eq_zero] at e
  exact e.trans (hb _ (ht v)).symm
end Edge

section Original
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M)

omit [FiniteDimensional ℂ V] in
/-- This works with any actual interval of support, even if the model's
nominal endpoints are not attained. -/
theorem extreme_iff {u v : ℤ} (hu : Q.fil u = ⊤) (hv : Q.fil (v+1) = ⊥)
    (f : Module.End ℂ V) :
    (∀ k w, w ∈ Q.fil k → f w ∈ Q.fil (k + (v-u))) ↔
      f ∈ (edge (Q.fil (u+1)) (Q.fil v)).range := by
  rw [mem_edge]
  constructor
  · intro h
    constructor
    · intro w
      have hw := h u w (by rw [hu]; trivial)
      rwa [show u + (v-u) = v by omega] at hw
    · intro w hw
      have he := h _ w hw
      rwa [show u+1+(v-u) = v+1 by omega, hv, Submodule.mem_bot] at he
  · rintro ⟨ht,ha⟩ k w hw
    rcases le_or_gt k u with h|h
    · exact Q.pos.anti (show k + (v-u) ≤ v by omega) (ht w)
    · rw [ha _ (Q.pos.anti (show u+1 ≤ k by omega) hw)]; exact zero_mem _

open Q478.Twelve.PolarizedFrames HodgeAdapter
variable {H : Type} [AddCommGroup H] [Module ℝ H] (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V)

/-- Reality determines the *opposite* endpoint, even for a flag supported on
an interval strictly smaller than the nominal interval of `M`. -/
theorem conjugate_ends {n v : ℤ}
    (hr : ∀ p w, w ∈ Q.grade p → sigma b w ∈ Q.grade (n-p))
    (hv : Q.fil (v+1) = ⊥) : Q.fil (n-v) = ⊤ ∧
      finrank ℂ (V ⧸ Q.fil (n-v+1)) = finrank ℂ (Q.fil v) := by
  have hu : Q.fil (n-v) = ⊤ := by
    apply top_unique
    intro w _
    rw [← Q.sum_Q w]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases le_or_gt (n-v) i with hi|hi
    · exact Q.pos.anti hi (Q.Q_mem i w).1
    have hz := Q.pos.anti (show v+1 ≤ n-i by omega) (hr i _ (Q.Q_mem i w)).1
    rw [hv, Submodule.mem_bot] at hz
    rw [← sigma_sigma b (Q.Q i w), hz, map_zero]
    exact zero_mem _
  refine ⟨hu,?_⟩
  let e : Q.grade v ≃ₗ[ℝ] Q.grade (n-v) :=
    { toFun := fun w ↦ ⟨sigma b w,hr _ _ w.property⟩
      invFun := fun w ↦ ⟨sigma b w,by
        have hw := hr _ _ w.property
        rwa [show n-(n-v) = v by omega] at hw⟩
      left_inv := fun w ↦ Subtype.ext (sigma_sigma b w)
      right_inv := fun w ↦ Subtype.ext (sigma_sigma b w)
      map_add' := fun w z ↦ Subtype.ext (map_add (sigma b) w.val z.val)
      map_smul' := fun c w ↦ Subtype.ext (map_smul (sigma b) c w.val) }
  have he := e.finrank_eq
  rw [finrank_real_of_complex,finrank_real_of_complex] at he
  have hlo := rank_step (grading Q) (n-v)
  have hhi := rank_step (grading Q) v
  rw [grading_step, hu, finrank_top] at hlo
  rw [grading_step, hv, finrank_bot] at hhi
  change finrank ℂ V = finrank ℂ (Q.grade (n-v)) + _ at hlo
  change finrank ℂ (Q.fil v) = finrank ℂ (Q.grade v) + 0 at hhi
  have hq := (Q.fil (n-v+1)).finrank_quotient_add_finrank
  omega

open scoped ComplexConjugate
/-- The character on the opposite quotient is the complex conjugate, not
necessarily the same character. This is why just preserving a line is not
the same as acting on it by a real character. -/
theorem conjugate_character {n v : ℤ}
    (hr : ∀ p w, w ∈ Q.grade p → sigma b w ∈ Q.grade (n-p))
    (g : Module.End ℂ V) (hg : ∀ p w, w ∈ Q.grade p → g w ∈ Q.grade p)
    (hc : ∀ w, sigma b (g w) = g (sigma b w)) {c : ℂ}
    (hs : ∀ w ∈ Q.fil v, g w = c • w) (w : V) :
    g w - conj c • w ∈ Q.fil (n-v+1) := by
  rw [← Q.sum_Q w, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rcases le_or_gt (n-v+1) i with hi|hi
  · exact Submodule.sub_mem _ (Q.pos.anti hi (hg _ _ (Q.Q_mem i w)).1)
      (Submodule.smul_mem _ _ (Q.pos.anti hi (Q.Q_mem i w).1))
  have he := congrArg (sigma b) (hs _ (Q.pos.anti (show v ≤ n-i by omega)
    (hr _ _ (Q.Q_mem i w)).1))
  rw [hc, sigma_sigma, sigma_smul, sigma_sigma] at he
  rw [he, sub_self]; exact zero_mem _
end Original

section Readout
variable {B V : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]

theorem rank_intersection (K R : Submodule ℂ (Module.End ℂ V))
    (e : B ≃ₗ[ℂ] K) (A : Submodule ℂ B) (he : ∀ w, w ∈ A ↔ (e w).val ∈ R) :
    finrank ℂ A = finrank ℂ ↥(K ⊓ R) := by
  let f := K.subtype.comp e.toLinearMap
  have hf : Function.Injective f := K.subtype_injective.comp e.injective
  have hm : A.map f = K ⊓ R := by
    apply Submodule.ext
    intro w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(e v).property, (he v).mp hv⟩
    · rintro ⟨hk,hr⟩
      obtain ⟨v,hv⟩ := e.surjective ⟨w,hk⟩
      have hw : f v = w := congrArg Subtype.val hv
      exact ⟨v,(he v).mpr (show f v ∈ R by rwa [hw]),hw⟩
  rw [← hm]
  exact (Submodule.equivMapOfInjective f hf A).finrank_eq

/-- In contrast to the determinant, the ordinary tensor square does not fix multiplicity. -/
theorem tensor_not_line [FiniteDimensional ℂ B] (A : HodgeGrading ℂ B) (p : ℤ)
    (hm : 1 < finrank ℂ (A.piece p)) :
    1 < finrank ℂ (↥(A.piece p) ⊗[ℂ] ↥(A.piece p)) := by
  rw [Module.finrank_tensorProduct]
  exact hm.trans_le (Nat.le_mul_of_pos_right _ (by omega))

/-- The Plücker line is a subspace of the exterior power of the *ambient*
fibre. One may use each filtration step, not just the last grade. -/
theorem plucker_line [FiniteDimensional ℂ B] (U : Submodule ℂ B) :
    finrank ℂ (exteriorPower.map (finrank ℂ U) U.subtype).range = 1 := by
  rw [LinearMap.finrank_range_of_inj (exteriorPower.map_injective_field U.subtype_injective),
    exteriorPower.finrank_eq, Nat.choose_self]

/-- No ordinary tensor expression having a higher-rank factor is a line,
even if the complementary tensor product is zero. -/
theorem tensor_factor_not_line [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (hm : 1 < finrank ℂ B) : finrank ℂ (B ⊗[ℂ] V) ≠ 1 := by
  rw [Module.finrank_tensorProduct]
  by_cases hz : finrank ℂ V = 0
  · rw [hz,mul_zero]; decide
  exact (hm.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))).ne'

theorem tensor_of_lines (hB : finrank ℂ B = 1) (hV : finrank ℂ V = 1) :
    finrank ℂ (B ⊗[ℂ] V) = 1 := by
  rw [Module.finrank_tensorProduct,hB,hV,one_mul]

/-- Determinants can instead be tensored step by step. Here the factors
are the actual Plücker images in the ambient exterior powers. -/
theorem plucker_tensor_line [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (U : Submodule ℂ B) (T : Submodule ℂ V) :
    finrank ℂ (↥(exteriorPower.map (finrank ℂ U) U.subtype).range ⊗[ℂ]
      ↥(exteriorPower.map (finrank ℂ T) T.subtype).range) = 1 := by
  exact tensor_of_lines (B := ↥(exteriorPower.map (finrank ℂ U) U.subtype).range)
    (V := ↥(exteriorPower.map (finrank ℂ T) T.subtype).range) (plucker_line U) (plucker_line T)
end Readout
end WindowWeights

open HodgeAdapter TransverseOrders Resolved BoundaryDetection LogPullback Deng
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.CentralPolarization
open WindowWeights
namespace SelectedFrame
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
namespace Restriction.BoxMarking
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)} {n : ℕ} {A : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ A ρ s)
local notation "z₀" => r.representative m.u

/-- No comparison of extensions is required: the marking reads the original
Tate-twisted VHS at its actual ordinary centre. -/
theorem rankAtCenter_effective (p : ℤ) :
    m.rankAtCenter p = finrank ℂ ((effective F.C h z₀).step p) := by
  unfold rankAtCenter stepRank
  rw [m.fil _ (logCenter_mem A m.hs m.hsρ),m.base]
  exact (a.ofSubmodule' _).finrank_eq

/-- The exact answer on any actual support interval, allowing arbitrary
chart fixers. In particular no equality with the full Hom space is assumed. -/
theorem rankAtCenter_extreme {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i)
    {u v : ℤ} (hu : (F.q i (F.C.Z.proj z₀)).fil u = ⊤) (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥) :
    m.rankAtCenter (width M + (v-u)) = finrank ℂ ↥(commutant (PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i))) ⊓
      (edge ((F.q i (F.C.Z.proj z₀)).fil (u+1)) ((F.q i (F.C.Z.proj z₀)).fil v)).range) := by
  rw [m.rankAtCenter_effective]
  apply rank_intersection _ _ (PureFrameGrading.coord b F.C i z₀)
  intro w
  rw [PureFrameTate.mem_step F.C h i z₀ hi, add_sub_cancel_left]
  exact extreme_iff _ hu hv _

theorem rankAtCenter_product {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i)
    {u v : ℤ} (hu : (F.q i (F.C.Z.proj z₀)).fil u = ⊤) (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)), ∃ c : ℂ, (∀ w, g w - c • w ∈ (F.q i (F.C.Z.proj z₀)).fil (u+1)) ∧
      (∀ w ∈ (F.q i (F.C.Z.proj z₀)).fil v, g w = c • w)) :
    m.rankAtCenter (width M + (v-u)) =
      finrank ℂ (V ⧸ (F.q i (F.C.Z.proj z₀)).fil (u+1)) * finrank ℂ ((F.q i (F.C.Z.proj z₀)).fil v) := by
  rw [m.rankAtCenter_extreme hi hu hv, inf_eq_right.mpr (edge_commutes _ _ hs), edge_rank]

/-- No artificial upper bound on the model has to be sharp. -/
theorem rankAtCenter_above {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i)
    {u v : ℤ} (hu : (F.q i (F.C.Z.proj z₀)).fil u = ⊤) (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥)
    {p : ℤ} (hp : width M + (v-u) < p) : m.rankAtCenter p = 0 := by
  rw [m.rankAtCenter_effective, Submodule.finrank_eq_zero]
  apply bot_unique
  intro w hw
  change w = 0
  apply (PureFrameGrading.coord b F.C i z₀).injective
  rw [map_zero]
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have hy := (PureFrameTate.mem_step F.C h i z₀ hi p w).mp hw u y (by rw [hu]; trivial)
  have he := (F.q i (F.C.Z.proj z₀)).pos.anti (show v+1 ≤ u+(p-width M) by omega) hy
  rw [hv,Submodule.mem_bot] at he
  exact he

theorem rankAtCenter_jump (p : ℤ) :
    m.rankAtCenter p - m.rankAtCenter (p+1) = finrank ℂ ((effective F.C h z₀).piece p) := by
  rw [m.rankAtCenter_effective, m.rankAtCenter_effective, rank_step, Nat.add_sub_cancel]

theorem rankAtCenter_supported {p : ℤ} (hp : 0 < m.rankAtCenter p) :
    ∃ q, p ≤ q ∧ 0 ≤ q ∧ q ≤ 2 * width M ∧
      (effective F.C h z₀).piece q ≠ ⊥ ∧ m.rankAtCenter q = m.rankAtCenter p := by
  rw [m.rankAtCenter_effective] at hp
  obtain ⟨q,hq,hg,he⟩ := next_supported _ (step_bounds F.C h z₀).2
    (show (effective F.C h z₀).step p ≠ ⊥ by intro e; rw [e,finrank_bot] at hp; exact lt_irrefl _ hp)
  obtain ⟨hl,hu⟩ := PureFrameTate.nonnegative F.C h z₀ hg
  refine ⟨q,hq,hl,sub_nonneg.mp hu,hg,?_⟩
  rw [m.rankAtCenter_effective, m.rankAtCenter_effective, he]

open Q478.Twelve.PolarizedFrames
/-- Only the action on the original top step is tested. The opposite quotient
is recovered by the real structure, including its stabilizer action. -/
theorem real_ends {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i) {d v : ℤ}
    (hr : ∀ p w, w ∈ (F.q i (F.C.Z.proj z₀)).grade p →
      sigma b w ∈ (F.q i (F.C.Z.proj z₀)).grade (d-p))
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℝ, ∀ w ∈ (F.q i (F.C.Z.proj z₀)).fil v, g w = (c : ℂ) • w) :
    ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℂ, (∀ w, g w - c • w ∈ (F.q i (F.C.Z.proj z₀)).fil (d-v+1)) ∧
        (∀ w ∈ (F.q i (F.C.Z.proj z₀)).fil v, g w = c • w) := by
  intro g hg
  obtain ⟨c,hc⟩ := hs g hg
  refine ⟨c,?_,hc⟩
  have he : ∀ w, sigma b (g w) = g (sigma b w) := by
    obtain ⟨a,_,rfl⟩ := hg
    exact sigma_extend b (actionReal H a).toLinearMap
  simpa only [Complex.conj_ofReal] using
    conjugate_character _ b hr g (h.preserves i _ hi g hg) he hc

/-- The extremal centralizer rank is the *square* of the actual Hodge number
under the top-character hypothesis, with no test on middle summands. -/
theorem rankAtCenter_square {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i) {d v : ℤ}
    (hr : ∀ p w, w ∈ (F.q i (F.C.Z.proj z₀)).grade p →
      sigma b w ∈ (F.q i (F.C.Z.proj z₀)).grade (d-p))
    (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℝ, ∀ w ∈ (F.q i (F.C.Z.proj z₀)).fil v, g w = (c : ℂ) • w) :
    m.rankAtCenter (width M + (v-(d-v))) = finrank ℂ ((F.q i (F.C.Z.proj z₀)).fil v) ^ 2 := by
  obtain ⟨hu,hl⟩ := conjugate_ends _ b hr hv
  rw [m.rankAtCenter_product hi hu hv (m.real_ends hi hr hs),hl,pow_two]
end Restriction.BoxMarking

namespace Restriction.GeneralChart
open Higgs.Plucker.Transverse Descent LocalFrames
variable {k : ℕ} {a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}
    {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀}
    {x : D.Z.ratPt} (I : r.GeneralChart h a D x)
local notation "A₀" => effective F.C h (r.representative I.m.u)

omit [IsOpenImmersion j.hom] in
/-- Read the centre rank in the anchored fibre over any ordinary point in the
patch. This does not assert that the limiting fibre has this rank. -/
theorem anchored_rank (p : ℤ) {z : D.Z.ratPt} (hz : z ∈ I.C.patch)
    (ho : z.val.support ∉ (Set.range D.w.hom)ᶜ) :
    finrank ℂ (I.anchoredStep p z) = I.m.rankAtCenter p :=
  ((I.patch.basis z).symm.ofSubmodule' (I.m.gauged p (I.t z))).finrank_eq.trans
    (I.m.gauged_rank p (I.at_off hz ho).1)

omit [IsOpenImmersion j.hom] in
/-- Compare centres through the ordinary locus of an overlap. The points
need neither be ordinary nor have the same number of normal axes. -/
theorem rankAtCenter_overlap {y : D.Z.ratPt} (K : r.GeneralChart h a D y) (p : ℤ)
    (hx : x ∈ K.C.patch) : I.m.rankAtCenter p = K.m.rankAtCenter p := by
  obtain ⟨z,hk,hi,hu⟩ := mem_closure_iff_nhds.mp (I.C.patch_dense I.C.mem_patch) _
    (K.C.open_patch.mem_nhds hx)
  have ho : z.val.support ∉ (Set.range D.w.hom)ᶜ := by
    obtain ⟨u,rfl⟩ := hu
    exact fun hn ↦ hn ⟨u.val.support,rfl⟩
  rw [← I.anchored_rank p hi ho, ← K.anchored_rank p hk ho, I.anchored_compare K p hi hk ho]

/-- An adjacent test on the actual fully gauged limit spaces. -/
def limitJump (p : ℤ) : ℕ :=
  finrank ℂ (limitSpan (𝓝[I.box] 0) (I.m.gauged p)) -
    finrank ℂ (limitSpan (𝓝[I.box] 0) (I.m.gauged (p+1)))

omit [IsOpenImmersion j.hom] in
/-- Start above the effective support, where the filtration is zero, and
propagate down. Empty grades require no estimate, even at crossings. -/
theorem rankBound_of_adjacent (p : ℤ)
    (ht : ∀ q : ℤ, p ≤ q → 0 ≤ q → q ≤ 2 * width M → (A₀).piece q ≠ ⊥ →
      I.m.rankAtCenter q < k → I.limitJump q ≤ finrank ℂ ((A₀).piece q)) :
    I.RankBound p := by
  suffices ∀ n : ℕ, ∀ q : ℤ, p ≤ q → 2 * width M < q+n → I.RankBound q from
    this (2 * width M + 1 - p).toNat p le_rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro q _ hq
    refine I.rankBound_of_proper q fun hl _ ↦ ?_
    obtain ⟨t,hle,_,hu,_,_⟩ := I.m.rankAtCenter_supported hl
    omega
  | succ n ih =>
    intro q hp hq
    refine I.rankBound_of_proper q fun _ hk ↦ ?_
    have hb := ih (q+1) (by omega) (by omega)
    by_cases he : (A₀).piece q = ⊥
    · refine I.rankBound_of_plateau ?_ hb
      rw [I.m.rankAtCenter_effective, I.m.rankAtCenter_effective, step_eq_next _ he]
    · have hq' := PureFrameTate.nonnegative F.C h (r.representative I.m.u) he
      have hj := ht q hp hq'.1 (sub_nonneg.mp hq'.2) he hk
      rw [← I.m.rankAtCenter_jump] at hj
      have ha := I.rankAtCenter_anti (show q ≤ q+1 by omega)
      unfold limitJump at hj
      unfold RankBound at hb ⊢
      omega
end Restriction.GeneralChart

namespace SectionModel
open Restriction Higgs Deng.AlgebraicBlocks
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.EffectiveVojta
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj WindowCompletion.inc
variable {l : ℕ} (X : F.SectionModel (l+1)) (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "Z₁" => X.T.B.Z
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency true

/-- The numerical jump of the actual window is a multiplicity of the effective
VHS at the chosen ordinary centre, without an extension assumption. -/
theorem weightJump_effective (j : ℤ) (i : Fin (l+1)) (x : (Z₁).ratPt) :
    X.weightJump h j i x = finrank ℂ ((effective F.C h (X.r.representative (𝒞 x).m.u)).piece (j + (i.val : ℤ))) := by
  unfold weightJump
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact (𝒞 x).m.rankAtCenter_jump _

/-- Unlike local freeness of the *extended* step, constancy of centre ranks
needs no boundary hypothesis: compare on a dense open overlap instead. -/
theorem weight_center_rank (p : ℤ) (x y : (Z₁).ratPt) :
    (𝒞 x).m.rankAtCenter p = (𝒞 y).m.rankAtCenter p := by
  have := ret_ratPt_connected (Z₁)
  have hc : IsLocallyConstant (fun z : (Z₁).ratPt ↦ (𝒞 z).m.rankAtCenter p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    filter_upwards [(𝒞 w).C.open_patch.mem_nhds (𝒞 w).C.mem_patch] with z hz
    exact (𝒞 z).rankAtCenter_overlap (𝒞 w) p hz
  exact hc.apply_eq_of_preconnectedSpace x y

/-- No absolute limiting rank is supplied, only excess dimensions of successive
limit spans. The test ends at the true effective support. -/
theorem weightBounds_of_adjacent (j : ℤ)
    (ht : ∀ x : (Z₁).ratPt, x.val.support ∈ Δ₁ →
      ∀ q : ℤ, j ≤ q → 0 ≤ q → q ≤ 2 * width M → (effective F.C h (X.r.representative (𝒞 x).m.u)).piece q ≠ ⊥ →
        (𝒞 x).m.rankAtCenter q < k₀ → (𝒞 x).limitJump q ≤ finrank ℂ ((effective F.C h (X.r.representative (𝒞 x).m.u)).piece q)) :
    X.WeightBounds h j := by
  intro i x hx _ _
  exact (𝒞 x).rankBound_of_adjacent _ fun q hq ↦ ht x hx q (by omega)

/-- Alternatively use actual joint monodromy. In the split branch, test only
occupied grades of a proper rank occurring in the window. Even a plateau
running past the chosen end is read at its last occupied position. -/
theorem weightBounds_of_mixed (j : ℤ)
    (hm : ∀ x : (Z₁).ratPt, x.val.support ∈ Δ₁ →
      (∃ d : ℕ, 0 < d ∧ ∀ χ ψ : Character (𝒞 x).m.transition,
        ∀ i ∈ normalAxes (𝒞 x).n (𝒞 x).C.dim, χ.val i ^ d = ψ.val i ^ d) ∨
      (∀ q : ℤ, j ≤ q → 0 ≤ q → q ≤ 2 * width M → (effective F.C h (X.r.representative (𝒞 x).m.u)).piece q ≠ ⊥ →
        (𝒞 x).m.rankAtCenter (j + ((l+1 : ℕ) : ℤ)) ≤ (𝒞 x).m.rankAtCenter q →
        (𝒞 x).m.rankAtCenter q < k₀ → (𝒞 x).m.SplitStep q)) : X.WeightBounds h j := by
  intro i x hx hp hk
  rcases hm x hx with ⟨d,hd,he⟩|hs
  · exact (𝒞 x).rankBound_mixed_powers _ hd he
  obtain ⟨q,hq,hl,hu,hg,he⟩ := (𝒞 x).m.rankAtCenter_supported hp
  apply (𝒞 x).rankBound_of_plateau he
  apply (𝒞 x).rankBound_mixed_split
  apply hs q (by omega) hl hu hg
  · rw [he]
    exact (𝒞 x).rankAtCenter_anti (by omega)
  · rwa [he]

/-- On an omitted crossing this test is vacuous. On the remaining crossings
only the real return along selected components needs to be unipotent. -/
theorem weightBounds_of_meridians (j : ℤ)
    (hm : ∀ x : (Z₁).ratPt, x.val.support ∈ Δ₁ →
      ∀ t, ((𝒞 x).ι t).val ∈ X.T.B.boundary.selected →
      IsNilpotent ((X.r.axisReturn X.T.B (𝒞 x).ι (𝒞 x).C (𝒞 x).m.hs (𝒞 x).m.hsρ t).val.toLinearMap -
        1 : Module.End ℝ (Commutant (J := J) G H F.A F.q F.i₀))) : X.WeightBounds h j := by
  intro i x hx _ _
  exact (𝒞 x).rankBound_cross_meridian _ (hm x hx)

section Extremes
/-- The two original Hodge numbers are read *before* taking the centralizer.
No limiting rank, top of a marked flag or `WeightBounds` is an input. -/
theorem weightTop_of_ends (x : (Z₁).ratPt) {i : J.obj.ratPt}
    (hi : F.C.Z.proj (X.r.representative (𝒞 x).m.u) ∈ F.A i) {u v : ℤ} (hu : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil u = ⊤)
    (hv : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (v+1) = ⊥)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)), ∃ c : ℂ, (∀ w, g w - c • w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (u+1)) ∧
      (∀ w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v, g w = c • w))
    (j : ℤ) (hj : j + ((l+1 : ℕ) : ℤ) = width M + (v-u))
    (hl : finrank ℂ (V ⧸ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (u+1)) = 1) (ht : finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v) = 1) :
    X.WeightTop h j := by
  refine ⟨x,?_⟩
  rw [Fin.val_last, hj, (𝒞 x).m.rankAtCenter_product hi hu hv hs, hl, ht, one_mul]

/-- If the true extreme Hom has dimension greater than one, moving the window
can never supply the required line, even without extension estimates. -/
theorem not_weightTop_of_ends (x : (Z₁).ratPt) {i : J.obj.ratPt}
    (hi : F.C.Z.proj (X.r.representative (𝒞 x).m.u) ∈ F.A i) {u v : ℤ} (hu : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil u = ⊤)
    (hv : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (v+1) = ⊥)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)), ∃ c : ℂ, (∀ w, g w - c • w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (u+1)) ∧
      (∀ w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v, g w = c • w))
    (j : ℤ)
    (hm : 1 < finrank ℂ (V ⧸ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (u+1)) * finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v)) :
    ¬X.WeightTop h j := by
  rintro ⟨y,hy⟩
  have hr := (X.weight_center_rank h _ x y).trans hy
  rcases le_or_gt (j + ((Fin.last (l+1)).val : ℤ)) (width M + (v-u)) with hle|hlt
  · have he := (𝒞 x).rankAtCenter_anti hle
    rw [hr,(𝒞 x).m.rankAtCenter_product hi hu hv hs] at he
    exact (not_lt_of_ge he) hm
  · rw [(𝒞 x).m.rankAtCenter_above hi hu hv hlt] at hr
    exact Nat.zero_ne_one hr
end Extremes

/-- A single original Hodge line at one point suffices if the chart stabilizer
acts by scalars on the original fibre. The lower end is not an input, nor is
the length or position of the support in the nominal flag. -/
theorem exists_weightTop_of_scalar (x : (Z₁).ratPt) {i : J.obj.ratPt}
    (hi : F.C.Z.proj (X.r.representative (𝒞 x).m.u) ∈ F.A i)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)), ∃ c : ℂ, ∀ w, g w = c • w) {v : ℤ}
    (hv : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (v+1) = ⊥)
    (ht : finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v) = 1) :
    ∃ j, X.WeightTop h j := by
  obtain ⟨n,hr⟩ := h.reality
  obtain ⟨hu,hl⟩ := conjugate_ends _ b (hr i _ hi) hv
  refine ⟨width M + (v-(n-v)) - ((l+1 : ℕ) : ℤ), ?_⟩
  refine X.weightTop_of_ends h x hi hu hv ?_ _ (sub_add_cancel _ _) (hl.trans ht) ht
  intro g hg
  obtain ⟨c,hc⟩ := hs g hg
  exact ⟨c,fun w ↦ by rw [hc,sub_self]; exact zero_mem _,fun w _ ↦ hc w⟩

/-- Exact support criterion at an arbitrary *single* marked centre. A window
can end on a plateau; the test here is on the actual last homogeneous piece.
There is no assumption on the action of chart fixers. -/
theorem exists_weightTop_iff_support (x : (Z₁).ratPt) :
    (∃ j, X.WeightTop h j) ↔
      ∃ p : ℤ, 0 ≤ p ∧ p ≤ 2 * width M ∧
        finrank ℂ ((effective F.C h (X.r.representative (𝒞 x).m.u)).piece p) = 1 ∧
        ∀ q, p < q → (effective F.C h (X.r.representative (𝒞 x).m.u)).piece q = ⊥ := by
  let z := X.r.representative (𝒞 x).m.u
  constructor
  · rintro ⟨j,y,hy⟩
    have hh := (X.weight_center_rank h _ x y).trans hy
    rw [(𝒞 x).m.rankAtCenter_effective] at hh
    obtain ⟨p,_,_,hp,hl⟩ := last_of_line _ (step_bounds F.C h z).2 hh
    have hn : (effective F.C h z).piece p ≠ ⊥ := by
      intro e
      rw [e,finrank_bot] at hl; contradiction
    obtain ⟨ha,hb⟩ := PureFrameTate.nonnegative F.C h z hn
    refine ⟨p,ha,sub_nonneg.mp hb,hl,fun q hq ↦ bot_unique ?_⟩
    exact ((effective F.C h z).piece_le_step (show p+1 ≤ q by omega)).trans hp.le
  · rintro ⟨p,_,_,hl,ha⟩
    refine ⟨p - ((l+1 : ℕ) : ℤ),x,?_⟩
    rw [Fin.val_last, sub_add_cancel, (𝒞 x).m.rankAtCenter_effective, step_eq_last _ ha, hl]

/-- Under a real character on the highest nonzero original step the criterion
is necessary as well as sufficient. In particular taking a Tate shift and
choosing new endpoints cannot fix a higher-dimensional highest step. -/
theorem exists_weightTop_iff_of_real_top (x : (Z₁).ratPt) {i : J.obj.ratPt}
    (hi : F.C.Z.proj (X.r.representative (𝒞 x).m.u) ∈ F.A i) {v : ℤ}
    (hv : (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil (v+1) = ⊥)
    (ht : 0 < finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v))
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℝ, ∀ w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v,
        g w = (c : ℂ) • w) :
    (∃ j, X.WeightTop h j) ↔
      finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v) = 1 := by
  obtain ⟨d,hr⟩ := h.reality
  obtain ⟨hu,hl⟩ := conjugate_ends _ b (hr i _ hi) hv
  have he := (𝒞 x).m.real_ends hi (hr i _ hi) hs
  constructor
  · rintro ⟨j,hj⟩
    by_contra hn
    refine X.not_weightTop_of_ends h x hi hu hv he j ?_ hj
    rw [hl]
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ ht)
  · intro hn
    exact ⟨width M + (v-(d-v)) - ((l+1 : ℕ) : ℤ),
      X.weightTop_of_ends h x hi hu hv he _ (sub_add_cancel _ _) (hl.trans hn) hn⟩

/-- One original one-dimensional step (not necessarily the last index of
its plateau) gives both arguments of `windowFull`. Test the adjacent limit
excess only at occupied proper grades within `l+1` of the actual top. The
vanishing test is an antecedent, deduced below, not an extra assumption. -/
theorem window_of_real_line (x : (Z₁).ratPt) {i : J.obj.ratPt}
    (hi : F.C.Z.proj (X.r.representative (𝒞 x).m.u) ∈ F.A i) {v : ℤ}
    (ht : finrank ℂ ((F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v) = 1)
    (hs : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℝ, ∀ w ∈ (F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))).fil v,
        g w = (c : ℂ) • w)
    (ha : ∀ y : (Z₁).ratPt, y.val.support ∈ Δ₁ → ∀ q : ℤ, 0 ≤ q → q ≤ 2 * width M →
      (effective F.C h (X.r.representative (𝒞 y).m.u)).piece q ≠ ⊥ →
      (𝒞 y).m.rankAtCenter (q + ((l+1 : ℕ) : ℤ) + 1) = 0 →
      (𝒞 y).m.rankAtCenter q < k₀ → (𝒞 y).limitJump q ≤
        finrank ℂ ((effective F.C h (X.r.representative (𝒞 y).m.u)).piece q)) :
    ∃ j, X.WeightTop h j ∧ X.WeightBounds h j := by
  let Q := F.q i (F.C.Z.proj (X.r.representative (𝒞 x).m.u))
  obtain ⟨t,_,he,hv,_⟩ := last_of_line (grading Q)
    (t := M.hi+1) (p := v) (by rw [grading_step]; exact Q.pos.bot)
    (by rw [grading_step]; exact ht)
  rw [grading_step] at he hv
  obtain ⟨d,hr⟩ := h.reality
  have hu := (conjugate_ends Q b (hr i _ hi) hv).1
  have hs' : ∀ g ∈ PureFrameGrading.stabilizerOps G b ((F.A i).domRestrict (F.q i)),
      ∃ c : ℝ, ∀ w ∈ Q.fil t, g w = (c : ℂ) • w := by rw [he]; exact hs
  refine ⟨width M + (t-(d-t)) - ((l+1 : ℕ) : ℤ),⟨x,?_⟩,?_⟩
  · rw [Fin.val_last, sub_add_cancel, (𝒞 x).m.rankAtCenter_square hi (hr i _ hi) hv hs']
    change finrank ℂ (Q.fil t) ^ 2 = 1
    rw [he,show finrank ℂ (Q.fil v) = 1 from ht,one_pow]
  · refine X.weightBounds_of_adjacent h _ ?_
    intro y hy q hq h0 h2 hg hk
    refine ha y hy q h0 h2 hg ?_ hk
    rw [X.weight_center_rank h _ y x]
    exact (𝒞 x).m.rankAtCenter_above hi hu hv (by omega)

#print axioms exists_weightTop_iff_support
#print axioms exists_weightTop_iff_of_real_top
#print axioms window_of_real_line
#print axioms Restriction.BoxMarking.rankAtCenter_square
#print axioms WindowWeights.tensor_factor_not_line
#print axioms WindowWeights.plucker_tensor_line
#print axioms weight_center_rank
#print axioms weightJump_effective
#print axioms weightBounds_of_adjacent
#print axioms weightBounds_of_mixed
#print axioms weightBounds_of_meridians
#print axioms weightTop_of_ends
#print axioms not_weightTop_of_ends
#print axioms exists_weightTop_of_scalar
#print axioms Restriction.BoxMarking.rankAtCenter_extreme
#print axioms Restriction.BoxMarking.rankAtCenter_supported
#print axioms WindowWeights.conjugate_ends
#print axioms WindowWeights.plucker_line
#print axioms WindowWeights.tensor_not_line
end SectionModel
end SelectedFrame
end Positive.Active
end
