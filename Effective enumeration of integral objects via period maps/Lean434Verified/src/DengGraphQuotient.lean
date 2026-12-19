import DengGraphMetric
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

/-! # Determinants of adjacent steps and their weighted product

Here the determinant frame on a quotient is the lower determinant frame
paired with the dual of the upper one. We include zero-dimensional graded
pieces and handle the empty step past the top without assuming holomorphy
of any graph coordinates outside the range of the flag.
-/
namespace Deng

theorem weighted_quotient_product {T : Type*} [CommMonoid T] (f g : ℤ → T)
    {m : ℤ} (hm : 0 ≤ m) (h : ∀ i, 0 < i → f i = g i * f (i+1)) :
    (∏ i ∈ Finset.Ioc 0 m, f i) =
      (∏ i ∈ Finset.Ioc 0 m, g i ^ i.toNat) * f (m+1) ^ m.toNat := by
  induction m,hm using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    have e : Finset.Ioc 0 (m+1) = insert (m+1) (Finset.Ioc 0 m) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hn : m+1 ∉ Finset.Ioc 0 m := by simp
    have ht : (m + 1).toNat = m.toNat + 1 := by omega
    rw [e, Finset.prod_insert hn, Finset.prod_insert hn, ih, h (m+1) (by omega), ht,
      mul_pow, pow_succ, pow_succ]
    ac_rfl
end Deng

namespace Higgs.Plucker
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {M : Model V} {N : Model W} {B Q : Flag M} {C : Flag N}

theorem markedChange_past_top (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (Q : Flag M) :
    (markedChange e h Q (M.hi+1)).det = 1 := by
  let : IsEmpty (Fin (stepRank B (M.hi+1))) := Fin.isEmpty_iff.mpr (by
    rw [stepRank, B.pos.bot]; simp)
  exact Matrix.det_isEmpty
end Higgs.Plucker
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}

def quotientFactor (i : ℤ) (p : D.Z.ratPt) : ℂ :=
  I.detProduct K {i} p / I.detProduct K {i+1} p

omit [IsOpenImmersion j.hom] in
theorem detProduct_past_top (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.detProduct K {2 * width M + 1} p = 1 := by
  rw [I.detProduct_eq K _ hi hk, Finset.prod_singleton]
  exact markedChange_past_top _ _ _

omit [IsOpenImmersion j.hom] in
theorem quotientFactor_hol {i : ℤ} (hi : i ∈ Finset.Icc 0 (2 * width M)) :
    HolOn (I.quotientFactor K i) (I.domain ∩ K.domain) := by
  rintro z ⟨hz,hk⟩
  have hu : HolAt (I.detProduct K {i+1}) z := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hi).2 with hlt|heq
    · apply I.hol_detProduct K _ ⟨hz,hk⟩
      rw [Finset.singleton_subset_iff, I.steps_eq, Finset.mem_Icc]
      have := (Finset.mem_Icc.mp hi).1
      omega
    · subst i
      apply (show HolAt (fun _ : D.Z.ratPt ↦ (1 : ℂ)) z from regAt_const).congr
      filter_upwards [I.open_domain.eventually_mem hz, K.open_domain.eventually_mem hk]
        with w hw hw' using (I.detProduct_past_top K hw hw').symm
  exact (I.hol_detProduct K (s := {i}) (by rw [Finset.singleton_subset_iff, I.steps_eq]; exact hi)
    ⟨hz,hk⟩).div hu (I.detProduct_ne K _ hz hk)

omit [IsOpenImmersion j.hom] in
theorem quotientFactor_ne (i : ℤ) (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.quotientFactor K i p ≠ 0 :=
  div_ne_zero (I.detProduct_ne K _ hi hk) (I.detProduct_ne K _ hi hk)

omit [IsOpenImmersion j.hom] in
theorem quotientFactor_comp (T : r.ResolvedPluckerChart h D) (i : ℤ)
    (hi : p ∈ I.domain) (hk : p ∈ K.domain) (ht : p ∈ T.domain) :
    I.quotientFactor K i p * K.quotientFactor T i p = I.quotientFactor T i p := by
  rw [quotientFactor, quotientFactor, quotientFactor, div_mul_div_comm,
    I.detProduct_comp K T _ hi hk ht, I.detProduct_comp K T _ hi hk ht]

omit [IsOpenImmersion j.hom] in
theorem positiveFactor_weighted (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.positiveFactor K p =
      ∏ i ∈ Finset.Ioc 0 (2 * width M), I.quotientFactor K i p ^ i.toNat := by
  have hh := weighted_quotient_product (fun i ↦ I.detProduct K {i} p)
    (fun i ↦ I.quotientFactor K i p) (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) (width_nonneg M))
    (fun i _ ↦ (div_mul_cancel₀ _ (I.detProduct_ne K {i+1} hi hk)).symm)
  rw [I.detProduct_past_top K hi hk, one_pow, mul_one] at hh
  refine Eq.trans ?_ hh
  rw [positiveFactor, I.detProduct_eq K _ hi hk]
  apply Finset.prod_congr rfl
  intro i _
  rw [I.detProduct_eq K _ hi hk, Finset.prod_singleton]

end ResolvedPluckerChart

def quotientCocycle (i : ℤ) (hi : i ∈ Finset.Icc 0 (2 * width M)) : HolCocycle Ω 𝓘 where
  domain I := Subtype.val ⁻¹' I.domain
  opened I := I.open_domain.preimage continuous_subtype_val
  cover := (r.positiveCocycle h D).cover
  factor I K p := I.quotientFactor K i p.val
  hol I K _ hp hk := (I.quotientFactor_hol K hi ⟨hp,hk⟩).comp regAt_subtype_val
  ne I K _ hp hk := I.quotientFactor_ne K i hp hk
  cocycle I K T _ hp hk ht := I.quotientFactor_comp K T i hp hk ht

#print axioms ResolvedPluckerChart.positiveFactor_weighted
#print axioms quotientCocycle
end SelectedFrame.Restriction
end Positive.Active
end
