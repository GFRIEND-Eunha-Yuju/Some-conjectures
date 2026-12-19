import GenusWeightedInverse40

/-! # Uniform readout by single-character rows -/
noncomputable section
open Filter Module
set_option autoImplicit false

namespace Positive.Active.Higgs.Plucker.RankClumping
open GeneralSNC Transverse
attribute [local instance] charsFintype

variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B}

/-- A rank bound on the limiting span gives a fixed, uniformly bounded
inverse estimate with each row supported on one joint primary block. -/
theorem block_rows_le (hc : ∀ j l, Commute (T j) (T l)) {d : ℕ} (hd : 0 < d)
    (hf : d ≤ finrank ℂ B) {ι : Type} {l : Filter ι} {U : ι → Submodule ℂ B}
    (hr : finrank ℂ (limitSpan l U) ≤ d) :
    ∃ (ψ : Fin d → Character T) (ℓ : ∀ j, block T (ψ j) →ₗ[ℂ] ℂ) (C : ℝ),
      0 < C ∧ ∀ᶠ y in l, ∀ v ∈ U y, ‖v‖ ≤ C * ‖blockReadout hc ψ ℓ v‖ := by
  classical
  have detects (x : B) (hx : x ≠ 0) : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  let P (L : B →ₗ[ℂ] ℂ) (_ : ℕ) := ∃ (χ : Character T) (f : block T χ →ₗ[ℂ] ℂ),
    L = f.comp (component hc χ).toLinearMap
  have h0 : P 0 0 := by
    let : Nontrivial B := Module.finrank_pos_iff.mp (lt_of_lt_of_le hd hf)
    obtain ⟨x,hx⟩ := exists_ne (0 : B)
    obtain ⟨χ,_⟩ := detects x hx
    exact ⟨χ,0,LinearMap.ext fun _ ↦ rfl⟩
  have hs (x : B) (hx : x ≠ 0) : ∃ L i, P L i ∧ L x ≠ 0 := by
    obtain ⟨χ,hχ⟩ := detects x hx
    obtain ⟨f,_,hf'⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
    refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,0,⟨χ,f.toLinearMap,rfl⟩,?_⟩
    change f (component hc χ x) ≠ 0
    rw [hf']
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)
  obtain ⟨a,_,ha,hi⟩ := exists_separating_rows P h0 hs _ hr
  choose ψ ℓ he using fun j : Fin d ↦ ha j.val
  refine ⟨ψ,ℓ,?_⟩
  apply uniform_inverse
  intro v hv h
  apply hi v hv
  funext j
  change a j.val v = 0
  rw [he j]
  exact congrFun h j

end Positive.Active.Higgs.Plucker.RankClumping
end

/-! # Uniform inverse in spectral coordinates on a single graded piece -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankArbitrary
open scoped InnerProductSpace
attribute [local instance] charsFintype

open Higgs.Plucker.RankClumping
open private properRank_mem_steps from DengGradedFrame
open private reweight component_reweight blockReadout_reweight from DengLimitRank
set_option maxRecDepth 4096

/-- After imposing fixed homogeneous rows on the higher step, every class
has a unique normalized lift. Its *individual* spectral coefficients carry
their own real weights, with a common logarithmic loss. No hypothesis on
the eigenvalues beyond the marking is used. -/
theorem grade_weighted_inverse_all (p : ℤ) :
    ∃ (ψ : Fin (m.rankAtCenter (p+1)) → Character m.transition)
      (ℓ : ∀ j, GeneralSNC.block m.transition (ψ j) →ₗ[ℂ] ℂ) (L : ℝ) (d : ℕ),
      0 < L ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
        let R := blockReadout m.commute ψ ℓ
        let Q := m.q (logBranch axes t)
        let g := m.gaugeAt (logBranch axes t)
        (∀ x : Cn k, ∃! v : Cn k, x - v ∈ m.gauged (p+1) t ∧ R v = 0) ∧
        ∀ v ∈ m.gauged p t, R v = 0 → ∀ χ : Character m.transition,
          mass axes χ.val t * ‖component m.commute χ v‖ ≤
            ‖component m.commute χ‖ * (L * logs axes t ^ d * hodgeNorm Q (Q.Q p (g v))) := by
  let G₀ := logPart m.commute m.character_unit axes
  have rows : ∃ (ψ : Fin (m.rankAtCenter (p+1)) → Character m.transition)
      (ℓ : ∀ j, GeneralSNC.block m.transition (ψ j) →ₗ[ℂ] ℂ) (C : ℝ),
      0 < C ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
      ∀ v ∈ m.correctedStep G₀ (p+1) t, ‖v‖ ≤ C * ‖blockReadout m.commute ψ ℓ v‖ := by
    by_cases hz : m.rankAtCenter (p+1) = 0
    · let ψ : Fin (m.rankAtCenter (p+1)) → Character m.transition :=
        fun j ↦ False.elim (Nat.not_lt_zero j.val (hz ▸ j.isLt))
      refine ⟨ψ,fun _ ↦ 0,1,one_pos,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht v hv
      have he : (m.q (logBranch axes t)).fil (p+1) = ⊥ :=
        Submodule.finrank_eq_zero.mp ((m.rank_eq ht (p+1)).trans hz)
      rw [correctedStep,he,Submodule.map_bot,Submodule.mem_bot] at hv
      simp [hv]
    have h0 := Nat.pos_of_ne_zero hz
    have hle : m.rankAtCenter (p+1) ≤ finrank ℂ (Cn k) := Submodule.finrank_le _
    apply block_rows_le m.commute h0 hle
    by_cases hf : m.rankAtCenter (p+1) < k
    · exact m.logarithmic_rank_arbitrary (p+1)
        (properRank_mem_steps (m.q (logCenter axes s)) (p+1) h0 hf)
    · exact (Submodule.finrank_le _).trans (by simpa [Cn] using le_of_not_gt hf)
  obtain ⟨ψ,ℓ,C,hC,hb⟩ := rows
  let R := blockReadout m.commute ψ ℓ
  let R' := R.toContinuousLinearMap
  obtain ⟨D,d,hD,hd⟩ := hodge_logs m.horiz m.hs m.hsρ
    (moderate_logPart m.commute m.character_unit axes ρ)
  refine ⟨ψ,ℓ,(1+C*‖R'‖)*D,d,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,hd] with t ht hR hD'
  let Q := m.q (logBranch axes t)
  let g := m.gaugeAt (logBranch axes t)
  let S := reweight m.commute m.character_unit axes t
  let U := m.gauged (p+1) t
  have hz (v : Cn k) (hv : R v = 0) : R (S v) = 0 := by
    funext j
    rw [show R (S v) j = _ from blockReadout_reweight m.commute m.character_unit ψ ℓ t v j,
      show blockReadout m.commute ψ ℓ v = 0 from hv,Pi.zero_apply,mul_zero]
  have hu (v : Cn k) (hv : v ∈ U) : ‖S v‖ ≤ C * ‖R (S v)‖ :=
    hR _ ⟨g v,(m.mem_gauged _ _).mp hv,rfl⟩
  have hinj : Function.Injective (R.domRestrict U) := by
    intro x y he
    have h := hu (x.val-y.val) (U.sub_mem x.property y.property)
    rw [hz _ (by rw [map_sub,sub_eq_zero]; exact he),norm_zero,mul_zero] at h
    exact Subtype.ext (sub_eq_zero.mp (S.map_eq_zero_iff.mp (norm_le_zero_iff.mp h)))
  have heq : finrank ℂ U = finrank ℂ (Fin (m.rankAtCenter (p+1)) → ℂ) := by
    rw [finrank_pi,Fintype.card_fin]; exact m.gauged_rank _ ht
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  constructor
  · intro x
    obtain ⟨w,hw⟩ := hsur (R x)
    change R w.val = R x at hw
    refine ⟨x-w.val,⟨by rw [sub_sub_cancel]; exact w.property,by rw [map_sub,hw,sub_self]⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    have hyw : (⟨x-y,hy⟩ : U) = w := hinj (by
      change R (x-y) = R w.val
      rw [map_sub,show R y = 0 from hy',sub_zero,hw])
    rw [← hyw]; exact (sub_sub_cancel x y).symm
  · intro v hv hv0 χ
    let z := Q.Q p (g v)
    let w := g.symm z
    have hgr : z ∈ Q.grade p := Q.Q_mem p _
    have hw : v-w ∈ U := by
      apply (m.mem_gauged (p+1) _).mpr
      change g (v-w) ∈ Q.fil (p+1)
      rw [map_sub,show g w = z from g.apply_symm_apply _]
      apply (projected_eq_iff Q ((m.mem_gauged p _).mp hv) hgr.1).mp
      rw [Q_on_grade Q _ hgr,ite_eq_left rfl]
    have hw' : ‖S w‖ ≤ D * logs axes t ^ d * hodgeNorm Q z := by
      have e := (hD' ((G₀ t).symm z)).2
      change ‖(G₀ t).symm z‖ ≤ _ * hodgeNorm Q (G₀ t ((G₀ t).symm z)) at e
      rw [LinearEquiv.apply_symm_apply] at e
      change ‖(G₀ t).symm (g (g.symm z))‖ ≤ _
      rwa [LinearEquiv.apply_symm_apply]
    have hsub := hu _ hw
    rw [map_sub,map_sub,hz _ hv0,zero_sub,norm_neg] at hsub
    have hs : ‖S v‖ ≤ (1+C*‖R'‖)*D * logs axes t ^ d * hodgeNorm Q z := by
      calc
        _ ≤ ‖S v-S w‖ + ‖S w‖ := norm_le_norm_sub_add _ _
        _ ≤ C * (‖R'‖ * ‖S w‖) + ‖S w‖ := add_le_add_left
          (hsub.trans (mul_le_mul_of_nonneg_left (R'.le_opNorm _) hC.le)) _
        _ = (1+C*‖R'‖) * ‖S w‖ := by ring
        _ ≤ (1+C*‖R'‖) * (D * logs axes t ^ d * hodgeNorm Q z) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = _ := by ring
    have hc := (component m.commute χ).le_opNorm (S v)
    rw [show component m.commute χ (S v) = _ from
      component_reweight m.commute m.character_unit χ t v,norm_smul,
      scalar_norm χ.val (fun i hi ↦ (ht i).2 hi)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

variable {m} {δ : ℝ} {p : ℤ} {l : ℕ}

/-- A linear lift of the actual quotient columns, normalized by one fixed
system of homogeneous rows. The two estimates are uniform in the entire
coefficient vector. `weightedSize` sums the separate real character masses;
no power of the product of radii is substituted for them. -/
theorem QuotColumns.weighted_inverse_all (X : m.QuotColumns δ p l) (hδ : 0 < δ) (hle : δ ≤ ρ) :
    ∃ (ψ : Fin (m.rankAtCenter (p+1)) → Character m.transition)
      (ℓ : ∀ j, GeneralSNC.block m.transition (ψ j) →ₗ[ℂ] ℂ) (L D : ℝ) (d e : ℕ),
      0 < L ∧ 0 < D ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n), t ∈ sncBox axes δ →
      ∃ P : Cn l →ₗ[ℂ] Cn k, ∀ u,
        (∑ j, u j • X.v j t) - P u ∈ m.gauged (p+1) t ∧
        blockReadout m.commute ψ ℓ (P u) = 0 ∧
        weightedSize m.commute axes t (P u) ≤ L * logs axes t ^ d * ‖X.gradeMeter hδ hle t u‖ ∧
        ‖X.gradeMeter hδ hle t u‖ ≤ D * logs axes t ^ e * weightedSize m.commute axes t (P u) := by
  obtain ⟨ψ,ℓ,C,d,hC,hb⟩ := m.grade_weighted_inverse_all p
  obtain ⟨D,e,hD,hd⟩ := hodge_logs m.horiz m.hs m.hsρ
    (moderate_logPart m.commute m.character_unit axes ρ)
  let J := ∑ χ, ‖component m.commute χ‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun χ _ ↦ norm_nonneg (component m.commute χ)
  refine ⟨ψ,ℓ,(1+J)*C,D,d,e,by positivity,hD,?_⟩
  filter_upwards [hb,hd] with t ht hd' htδ
  let R := blockReadout m.commute ψ ℓ
  let U := m.gauged (p+1) t
  let Q := m.q (logBranch axes t)
  let g := m.gaugeAt (logBranch axes t)
  let F₀ := Fintype.linearCombination ℂ (fun j ↦ X.v j t)
  choose v hv using fun j ↦ (ht.1 (X.v j t)).exists
  let P := Fintype.linearCombination ℂ v
  refine ⟨P,fun u ↦ ?_⟩
  have hu : F₀ u - P u ∈ U := by
    simp only [F₀,P,Fintype.linearCombination_apply,← Finset.sum_sub_distrib,← smul_sub]
    exact U.sum_mem fun j _ ↦ U.smul_mem _ (hv j).1
  have hz : R (P u) = 0 := by
    simp only [P,Fintype.linearCombination_apply,map_sum,map_smul]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show R (v j) = 0 from (hv j).2,smul_zero]
  have hF : F₀ u ∈ m.gauged p t := by
    simp only [F₀,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j) (X.mem _ htδ j)
  have hP : P u ∈ m.gauged p t := by
    have h := (m.gauged p t).sub_mem hF (m.gauged_anti t (show p ≤ p+1 by omega) hu)
    rwa [sub_sub_cancel] at h
  have he : ‖X.gradeMeter hδ hle t u‖ = hodgeNorm Q (Q.Q p (g (P u))) := by
    rw [X.norm_gradeMeter,X.read_at_branch hδ hle htδ]
    apply congrArg (hodgeNorm Q)
    apply (projected_eq_iff Q ((m.mem_gauged _ _).mp hF) ((m.mem_gauged _ _).mp hP)).mpr
    change g (F₀ u) - g (P u) ∈ Q.fil (p+1)
    rw [← map_sub]; exact (m.mem_gauged _ _).mp hu
  refine ⟨hu,hz,?_,?_⟩
  · have hl := Finset.sum_le_sum (s := Finset.univ) fun χ _ ↦ ht.2 (P u) hP hz χ
    rw [← Finset.sum_mul] at hl
    rw [he]
    refine hl.trans ?_
    rw [mul_assoc (1+J),mul_assoc (1+J)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) d))
        (Real.sqrt_nonneg _))
  · let S := reweight m.commute m.character_unit axes t
    have hsum : ‖S (P u)‖ ≤ weightedSize m.commute axes t (P u) := by
      refine (congrArg norm (sum_components m.commute (S (P u))).symm).le.trans
        ((norm_sum_le _ _).trans ?_)
      apply Finset.sum_le_sum
      intro χ _
      rw [Submodule.norm_coe,show component m.commute χ (S (P u)) = _ from
        component_reweight m.commute m.character_unit χ t (P u),norm_smul,
        scalar_norm χ.val (fun i hi ↦ (htδ i).2 hi)]
    let G₀ := logPart m.commute m.character_unit axes
    have hh : hodgeNorm Q (g (P u)) ≤ D * logs axes t ^ e * ‖S (P u)‖ := by
      have h := (hd' (S (P u))).1
      change hodgeNorm Q (G₀ t ((G₀ t).symm (g (P u)))) ≤ _ at h
      rwa [LinearEquiv.apply_symm_apply] at h
    rw [he]
    exact (hodgeNorm_projection Q p _).trans (hh.trans (mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) e))))

#print axioms grade_weighted_inverse_all
#print axioms QuotColumns.weighted_inverse_all
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
