import DengWeightMap

/-! # Restriction of zero-weight germs past additional boundary components

Here D is the active boundary and E is the full reduced inverse image. The
restriction from the complement of D to that of E is not the restriction to a
smaller neighbourhood of the centre. In particular its image filter need not
be the punctured filter for D. The comparison uses divisibility of equations.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s : OffOn D U → κ → ℂ}

/-- Forget only that a point avoids the extra components. -/
def OffOn.forget (i : D ⊆ E) (p : OffOn E U) : OffOn D U :=
  ⟨⟨p.val.val, fun h => p.val.property (i h)⟩, p.property⟩

abbrev extraMetric (i : D ⊆ E) (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) :=
  fun p => m (OffOn.forget i p)

theorem OffOn.hol_forget (i : D ⊆ E) (p : OffOn E U) : HolAt (OffOn.forget i) p :=
  regAt_subtype.mpr (regAt_subtype.mpr (hol_val_val p))

theorem punctOn_forget (i : D ⊆ E) (y : Y.ratPt) (U : Set Y.ratPt) :
    Tendsto (OffOn.forget i) (punctOn E y U) (punctOn D y U) := by
  apply tendsto_comap_iff.mpr
  apply tendsto_comap_iff.mpr
  exact ((punct_val E y).comp (punctOn_val E y U)).mono_right
    (nhdsWithin_mono _ (fun _ hp hd => hp (i hd)))

/-- The small-boundary equation divides the full-boundary equation. -/
theorem Equation.extra_bound (a : Equation D y) (b : Equation E y) (i : D ⊆ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 y, b.radius p ≤ C * a.radius p := by
  have hi : (boundaryIdeal E).stalk y.val.support ≤ (boundaryIdeal D).stalk y.val.support := by
    have hi := boundaryIdeal_antitone i
    rw [le_iff_stalk] at hi
    exact hi _
  rw [b.gen, a.gen, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hi
  obtain ⟨u,hu⟩ := hi
  obtain ⟨c,hc,he⟩ := Y.X.exists_regAt u
  have hs := b.regular.eventuallyEq (a.regular.mul hc) (by rw [Pi.mul_apply,he]; exact hu)
  have ht : Tendsto (fun p : Y.ratPt => p.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  have hct : ContinuousAt (fun p : Y.ratPt => ‖p.val.eval c‖) y :=
    (hc.holAt_eval.continuousAt.comp continuousAt_subtype_val).norm
  refine ⟨‖y.val.eval c‖ + 1,by positivity,?_⟩
  filter_upwards [ht.eventually hs, hct.tendsto.eventually_lt_const (lt_add_one _)] with p hp hcp
  have eq : p.val.eval b.a = p.val.eval a.a * p.val.eval c := by
    rw [← map_mul]; exact congrArg p.val.evalOs hp
  rw [Equation.radius,eq,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hcp.le (norm_nonneg _)

theorem Slow.extra (i : D ⊆ E) (hE : IsClosed E) (a : Equation D y) (b : Equation E y)
    {f : OffOn D U → ℝ} (hf : Slow (punctOn D y U) (fun p => a.radius p.val.val) f) :
    Slow (punctOn E y U) (fun p => b.radius p.val.val) (f ∘ OffOn.forget i) := by
  obtain ⟨C,hC,hb⟩ := a.extra_bound b i
  refine hf.pullback_dvd (punctOn_forget i y U) hC (N := 1) one_pos
    (((punct_val E y).comp (punctOn_val E y U)).eventually (b.pos hE)) ?_
  filter_upwards [((punct_nhds E y).comp (punctOn_val E y U)).eventually hb] with p hp
  rw [pow_one]; exact hp

theorem ZeroWeight.extra (hs : ZeroWeight m s) (i : D ⊆ E) (hE : IsClosed E)
    (hc : (boundaryIdeal D).IsCartier) :
    ZeroWeight (V := fun p => V (OffOn.forget i p)) (extraMetric i m) (s ∘ OffOn.forget i) := by
  refine ⟨fun j p => (hs.hol j _).comp (OffOn.hol_forget i p),?_⟩
  intro z hz b
  obtain ⟨a⟩ := equation_exists hc z
  exact (hs.slow z hz a).extra i hE a b

theorem WeightNear.extra (hs : WeightNear m y s) (i : D ⊆ E) (hE : IsClosed E)
    (hc : (boundaryIdeal D).IsCartier) :
    WeightNear (V := fun p => V (OffOn.forget i p)) (extraMetric i m) y (s ∘ OffOn.forget i) := by
  constructor
  · filter_upwards [(punctOn_forget i y U).eventually hs.1] with p hp k
    exact (hp k).comp (OffOn.hol_forget i p)
  filter_upwards [hs.2] with z hz b
  obtain ⟨a⟩ := equation_exists hc z
  exact (hz a).extra i hE a b

/-- The intrinsic restriction map uses no frame. -/
def weightExtra (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (y : Y.ratPt)
    (i : D ⊆ E) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier) :
    weightStalk m y →ₗ[HolOs y]
      weightStalk (V := fun p => V (OffOn.forget i p)) (extraMetric i m) y where
  toFun g := ⟨g.val.compTendsto _ (punctOn_forget i y U), by
    obtain ⟨s, hs, he⟩ := g.property
    rw [← he, Germ.coe_compTendsto]
    exact ⟨_, hs.extra i hE hc, rfl⟩⟩
  map_add' := by rintro ⟨_, s, _, rfl⟩ ⟨_, t, _, rfl⟩; rfl
  map_smul' := by rintro a ⟨_, s, _, rfl⟩; rfl

theorem weightExtra_frame {ι : Type*} [Fintype ι] {v : ι → OffOn D U → κ → ℂ}
    (i : D ⊆ E) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier)
    (hv : ∀ j, WeightNear m y (v j)) (u : ι → HolOs y) :
    weightExtra m y i hE hc (weightMap hv u) = weightMap (fun j => (hv j).extra i hE hc) u := by
  simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  rfl

#print axioms Equation.extra_bound
#print axioms WeightNear.extra
#print axioms weightExtra_frame
end Positive.Active.Deng
end
