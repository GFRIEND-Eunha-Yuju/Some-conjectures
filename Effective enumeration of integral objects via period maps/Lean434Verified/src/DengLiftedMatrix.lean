import DengLoweringAnalytic

/-! # The graded differential matrix on the logarithmic cover

A projected frame consists only of analytic lifts in the filtration whose
classes form a basis. The coordinate matrix is constructed from the actual
period differential. Its uniqueness, entrywise analyticity, and invariance
under a change of analytic lift are consequences, not data in the frame.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature PolyDisc Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {r t d : ℕ} {F : Cn d → Flag M} {p : ℤ} {ρ : ℝ}
  {A : Finset (Fin d)} {z : Cn d}

structure ProjectedFrame (F : Cn d → Flag M) (A : Finset (Fin d)) (ρ : ℝ) (p : ℤ) (r : ℕ) where
  lift : Fin r → Cn d → V
  sec : ∀ z ∈ logBox A ρ, ∀ i, IsSection (fun y => (F y).fil) z p (lift i)
  ind : ∀ z ∈ logBox A ρ, LinearIndependent ℂ (fun i => (F z).Q p (lift i z))
  span : ∀ z ∈ logBox A ρ, Submodule.span ℂ (Set.range fun i => (F z).Q p (lift i z)) =
    (F z).grade p

namespace ProjectedFrame
variable (S : ProjectedFrame F A ρ p r) (T : ProjectedFrame F A ρ (p-1) t)

def read (z : Cn d) : Cn r →ₗ[ℂ] V :=
  Fintype.linearCombination ℂ fun i => (F z).Q p (S.lift i z)

theorem read_single (z : Cn d) (i : Fin r) :
    S.read z (Pi.single i 1) = (F z).Q p (S.lift i z) := by
  simp [read,Fintype.linearCombination_apply,Pi.single_apply]

theorem read_injective (hz : z ∈ logBox A ρ) : Function.Injective (S.read z) :=
  (S.ind z hz).fintypeLinearCombination_injective

theorem read_mem (z : Cn d) (v : Cn r) : S.read z v ∈ (F z).grade p := by
  rw [read,Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ((F z).Q_mem p _))

theorem read_range (hz : z ∈ logBox A ρ) : LinearMap.range (S.read z) = (F z).grade p := by
  ext w
  rw [← S.span z hz,Submodule.mem_span_range_iff_exists_fun,LinearMap.mem_range]
  simp only [read,Fintype.linearCombination_apply]

/-- Solve for the actual coordinate matrix, uniquely, with no chosen
complement outside the graded subspace in the conclusion. -/
theorem existsUnique_matrix (hz : z ∈ logBox A ρ) (w : Cn d) :
    ∃! L : Cn r →ₗ[ℂ] Cn t, ∀ v, T.read z (L v) = lowering F z w (S.read z v) := by
  obtain ⟨g,hg⟩ := (T.read z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (T.read_injective hz))
  let L := g.comp ((lowering F z w).comp (S.read z))
  have h (v) : T.read z (L v) = lowering F z w (S.read z v) := by
    have hm : lowering F z w (S.read z v) ∈ LinearMap.range (T.read z) := by
      rw [T.read_range hz]; exact lowering_degree _ _ _ p _ (S.read_mem z v)
    obtain ⟨u,hu⟩ := hm
    change T.read z (g (lowering F z w (S.read z v))) = _
    rw [← hu, show g (T.read z u) = u from DFunLike.congr_fun hg u]
  exact ⟨L,h,fun L' h' => LinearMap.ext fun v => T.read_injective hz ((h' v).trans (h v).symm)⟩

theorem exists_raw (a : Cn d) :
    ∃ L : Fin d → Cn d → Cn r →ₗ[ℂ] Cn t, ∀ k, ∀ z ∈ logBox A ρ, ∀ v,
      T.read z (L k z v) = lowering F z (logVector A a z k) (S.read z v) := by
  choose! L h using fun (k : Fin d) z (hz : z ∈ logBox A ρ) =>
    (S.existsUnique_matrix T hz (logVector A a z k)).exists
  exact ⟨L,h⟩

/-- A total representative; all evaluations in the statements below occur
on the logarithmic box, where `existsUnique_matrix` fixes the value. -/
def raw (a : Cn d) := (S.exists_raw T a).choose

theorem raw_apply (a : Cn d) (k : Fin d) (hz : z ∈ logBox A ρ) (v : Cn r) :
    T.read z (S.raw T a k z v) = lowering F z (logVector A a z k) (S.read z v) :=
  (S.exists_raw T a).choose_spec k z hz v

theorem raw_unique (a : Cn d) (k : Fin d) (hz : z ∈ logBox A ρ)
    {L : Cn r →ₗ[ℂ] Cn t} (h : ∀ v, T.read z (L v) = lowering F z (logVector A a z k) (S.read z v)) :
    L = S.raw T a k z := (S.existsUnique_matrix T hz _).unique h (S.raw_apply T a k hz)

theorem raw_congr (a : Cn d) (k : Fin d) (hz : z ∈ logBox A ρ)
    (S' : ProjectedFrame F A ρ p r) (T' : ProjectedFrame F A ρ (p-1) t)
    (hs : S'.read z = S.read z) (ht : T'.read z = T.read z) :
    S'.raw T' a k z = S.raw T a k z := by
  apply S.raw_unique T a k hz
  intro v
  rw [← hs,← ht,S'.raw_apply T' a k hz]

omit [FiniteDimensional ℂ V] in
theorem analytic_logVector (A : Finset (Fin d)) (a z : Cn d) (k : Fin d) :
    AnalyticAt ℂ (fun y => logVector A a y k) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases e : i = k
  · subst i; by_cases hk : k ∈ A
    · simp only [logVector,Pi.single_eq_same,ite_eq_left hk]; exact analyticAt_const
    · simp only [logVector,Pi.single_eq_same,ite_eq_right hk]
      exact analyticAt_const.add ((ContinuousLinearMap.proj k : Cn d →L[ℂ] ℂ).analyticAt z)
  · simp only [logVector,Pi.single_eq_of_ne e]; exact analyticAt_const

theorem raw_analytic (hf : ∀ z ∈ logBox A ρ, HAt F z) (hz : z ∈ logBox A ρ)
    (a : Cn d) (k : Fin d) (j : Fin r) :
    AnalyticAt ℂ (fun y => S.raw T a k y (Pi.single j 1)) z := by
  have hn := (logBox_open A).mem_nhds hz
  refine analytic_lowering_coeff (F := F) (v := T.lift) (s := S.lift j)
    (w := fun y => logVector A a y k) (eventually_mem_set.mpr hn |>.mono hf)
    (S.sec z hz j) (T.sec z hz) (T.ind z hz) (analytic_logVector A a z k) ?_
  filter_upwards [hn] with y hy
  have he := S.raw_apply T a k hy (Pi.single j 1)
  rw [S.read_single,read,Fintype.linearCombination_apply] at he
  exact he.symm

#print axioms existsUnique_matrix
#print axioms raw_apply
#print axioms raw_congr
#print axioms raw_analytic
end ProjectedFrame
end Positive.Active.Deng
end
