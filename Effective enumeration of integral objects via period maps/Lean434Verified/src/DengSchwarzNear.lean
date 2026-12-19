import HiggsSchwarzBox
import DengWeightDescent

/-! # From horizontal Schwarz estimates to zero-weight Higgs morphisms

The ordinary coordinates of an SNC chart need not vanish at the centre.
Keep their offsets in the lifted logarithmic vector fields.  We differentiate
only the covering projection, never a discontinuous choice of logarithm.
The final estimate uses the actual Hodge metrics on possibly different grades.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature PolyDisc Higgs.Plucker
namespace Deng
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ : Type*} [DecidableEq ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}

/-- A uniform metric comparison on one punctured neighbourhood suffices at
all nearby centres, even where the local equation does not vanish. -/
theorem HiggsNear.of_rectangular_bound (hD : IsClosed D) {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (ha : ∀ᶠ p in punctOn D y U, ∀ i j, HolAt (fun q => A q (Pi.single i 1) j) p)
    {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ p in punctOn D y U, ∀ v, ‖n p (A p v)‖ ≤ B * ‖m p v‖) :
    HiggsNear m n y A := by
  refine ⟨ha, ?_⟩
  have he : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, ∀ v, ‖n p (A p v)‖ ≤ B * ‖m p v‖ := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at hb ⊢
    exact eventually_nhds_nhdsWithin.mpr hb
  filter_upwards [he] with z hz a ε hε
  have hr : 0 < a.radius z + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hc : ContinuousAt a.radius z := a.holAt_evalFn.continuousAt.norm
  refine ⟨B * (a.radius z + 1) ^ ε, mul_pos hB (Real.rpow_pos_of_pos hr _), ?_⟩
  filter_upwards [hz, ((punct_nhds D z).comp (punctOn_val D z U)).eventually
      (hc.tendsto.eventually_lt_const (lt_add_one _)),
      ((punct_val D z).comp (punctOn_val D z U)).eventually (a.pos hD)] with p hp hq h0 v
  change 0 < a.radius p.val.val at h0
  apply (hp v).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.rpow_neg h0.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos h0 _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le hq.le hε.le) hB.le

variable {d : ℕ} {A : Finset (Fin d)} {s ρ : ℝ} {a z : Cn d}

/-- Lift the vector dual to `dw_k/w_k` for `w = a + logProjection A z`.
Here `a` vanishes in each deleted direction. -/
def logVector (A : Finset (Fin d)) (a z : Cn d) (k : Fin d) : Cn d :=
  Pi.single k (if k ∈ A then -1 else a k + z k)

theorem logProjection_fderiv (A : Finset (Fin d)) (z v : Cn d) (i : Fin d) :
    fderiv ℂ (logProjection A) z v i =
      if i ∈ A then Complex.exp (-(z i)) * (-(v i)) else v i := by
  let γ : ℂ → Cn d := fun t => z + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z)
  have he : γ 0 = z := by simp [γ]
  have h := (logProjection_analytic A (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [he] at h
  have hi := hasDerivAt_pi.mp h i
  have hu := hasDerivAt_pi.mp hγ i
  split_ifs with hmem
  · have hv := hu.neg.cexp
    simp only [Pi.neg_apply,he] at hv
    apply hi.unique
    simpa only [Function.comp_apply,logProjection,ite_eq_left hmem] using hv
  · apply hi.unique
    simpa only [Function.comp_apply,logProjection,ite_eq_right hmem] using hu

theorem logVector_push (ha : ∀ i ∈ A, a i = 0) (z : Cn d) (k : Fin d) :
    fderiv ℂ (logProjection A) z (logVector A a z k) =
      Pi.single k ((a + logProjection A z) k) := by
  ext i
  rw [logProjection_fderiv]
  by_cases h : i = k
  · subst i
    by_cases hk : k ∈ A
    · simp [logVector,logProjection,hk,ha k hk]
    · simp [logVector,logProjection,hk]
  · simp [logVector,Pi.single_eq_of_ne h]

theorem norm_logVector_le (a : Cn d) (hz : z ∈ logSubbox A s) (k : Fin d) :
    ‖logVector A a z k‖ ≤ max 1 (‖a‖ + s) := by
  have hp : 0 ≤ max 1 (‖a‖ + s) := zero_le_one.trans (le_max_left _ _)
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_
  by_cases h : i = k
  · subst i
    by_cases hk : k ∈ A
    · simpa only [logVector,Pi.single_eq_same,ite_eq_left hk,norm_neg,norm_one] using
        (le_max_left (1:ℝ) (‖a‖ + s))
    · have ht := hz k
      simp only [logVector,Pi.single_eq_same,ite_eq_right hk] at ht ⊢
      exact (norm_add_le _ _).trans ((add_le_add (norm_le_pi_norm a k) ht).trans (le_max_right _ _))
  · simpa only [logVector,Pi.single_eq_of_ne h,norm_zero] using hp

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {M : Model H} {F : Cn d → Flag M}

/-- One constant for every projected input and every logarithmic direction.
It also works when the ordinary coordinates have arbitrary offsets. -/
theorem uniform_logVector (M : Model H) (b : ℤ) (a : Cn d) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset (Fin d)) (F : Cn d → Flag M),
      (∀ z ∈ logBox A ρ, HAt F z) → ∀ z ∈ logSubbox A s, ∀ k, ∀ v ∈ (F z).grade b,
      hodgeNorm (F z) (lowering F z (logVector A a z k) v) ≤ K * hodgeNorm (F z) v := by
  obtain ⟨C,hC,h⟩ := uniform_lowering_logBox M b hs hsρ
  let R := max 1 (‖a‖ + s)
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R * C,mul_pos hr hC,?_⟩
  intro A F hf z hz k v hv
  have hw : ‖(R : ℂ)⁻¹ • logVector A a z k‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact norm_logVector_le a hz k
  have h' := h A F hf z hz _ hw v
  rw [Q_on_grade _ _ hv,ite_eq_left rfl,map_smul,LinearMap.smul_apply,
    GeneralSNC.hodgeNorm_complex,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,
    inv_mul_le_iff₀ hr,← mul_assoc] at h'
  exact h'

/-- Holomorphic punctured matrices representing the graded horizontal
operator in Hodge-isometric frames satisfy all nearby weight inequalities.
No extension, estimate on the entries, or bound on winding is required. -/
theorem HiggsNear.of_logLowering (hD : IsClosed D) {b : ℤ} {t : OffOn D U → Cn d}
    (hs : 0 < s) (hsρ : s < ρ) (hf : ∀ z ∈ logBox A ρ, HAt F z)
    (ht : ∀ᶠ q in punctOn D y U, t q ∈ sncSubbox A s)
    {L : Fin d → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hl : ∀ᶠ q in punctOn D y U, ∀ k i j, HolAt (fun p => L k p (Pi.single i 1) j) q)
    {u : OffOn D U → (ι → ℂ) → H} {v : OffOn D U → (κ → ℂ) → H}
    (hu : ∀ᶠ q in punctOn D y U, ∀ w, u q w ∈ (F (logBranch A (t q))).grade b ∧
      ‖m q w‖ = hodgeNorm (F (logBranch A (t q))) (u q w))
    (hv : ∀ᶠ q in punctOn D y U, ∀ w, ‖n q w‖ = hodgeNorm (F (logBranch A (t q))) (v q w))
    (he : ∀ᶠ q in punctOn D y U, ∀ k w, v q (L k q w) =
      lowering F (logBranch A (t q)) (logVector A a (logBranch A (t q)) k) (u q w)) :
    ∀ k, HiggsNear m n y (L k) := by
  obtain ⟨K,hK,h⟩ := uniform_logVector M b a hs hsρ
  intro k
  refine HiggsNear.of_rectangular_bound hD (hl.mono fun _ hq => hq k) hK ?_
  filter_upwards [ht,hu,hv,he] with q hq huq hvq heq w
  rw [hvq,heq,(huq w).2]
  exact h A F hf _ (logWindow_subbox (logBranch_window hq)) k _ (huq w).1

#print axioms HiggsNear.of_rectangular_bound
#print axioms logProjection_fderiv
#print axioms logVector_push
#print axioms norm_logVector_le
#print axioms uniform_logVector
#print axioms HiggsNear.of_logLowering
end Deng
end Positive.Active
end
