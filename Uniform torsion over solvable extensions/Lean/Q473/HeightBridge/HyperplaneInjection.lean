import Q473.HeightBridge.HyperplaneGerms
import Q473.HeightBridge.HyperplaneRepresentatives
import Q473.HeightBridge.HyperplaneLocalCoefficients

/-! Passing from compatible coefficients on a cover to twisted sections
on the full Cartier divisor. -/

namespace Q473.Height.LineAtlas
noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem injective_of_trivial_kernel {k V W : Type} [Field k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W] (f : V →ₗ[k] W)
    (h : ∀ v, f v = 0 → v = 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr h

variable {k F A T : Type} [Field k] [Field F] [Algebra k F] [TopologicalSpace T]
    (L : LineAtlas k F A) (σ : ↥L.Hyper)
    (R : T → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : T → F) (U : A → Set T)
    (hσ : σ.val = 1) (hg : ∀ p, G p ≠ 0)
    (hop : ∀ a, IsOpen (U a)) (cover : ∀ p, ∃ a, p ∈ U a)
    (eqv : ∀ a z, z ∈ L.chart a ↔ ∀ p ∈ U a, z ∈ R p)
    (overlap : ∀ a b z, z ∈ L.overlap a b ↔ ∀ p ∈ U a ∩ U b, z ∈ R p)
    (units : ∀ a p, p ∈ U a → L.H a / G p ∈ R p ∧ G p / L.H a ∈ R p)

include hσ hg hop cover eqv overlap units

theorem hyperplane_injection (d : ℕ) :
    ∃ φ : ↥(L.hyperplaneSections σ d) →ₗ[k] ↥(HyperplaneGerms.sections k R constants G d),
      Function.Injective φ := by
  classical
  choose j hj using cover
  let w : ↥(L.hyperplaneSections σ d) →ₗ[k] (T → F) :=
    { toFun := fun v p => (L.chartLift σ (j p) (v.val (j p))).val * L.H (j p) ^ d
      map_add' := by
        intro v v'
        funext p
        simp [add_mul]
      map_smul' := by
        intro c v
        funext p
        simp }
  have hdiff (v : ↥(L.hyperplaneSections σ d)) (a : A) (p : T) (hp : p ∈ U a) :
      (w v p - (L.chartLift σ a (v.val a)).val * L.H a ^ d) / G p ^ d * G p ∈ R p :=
    twist_difference (R p) d _ _ _ _ _ (L.H_ne a) (L.H_ne (j p)) (hg p)
      ((overlap a (j p) _).mp (L.chartLift_overlap σ hσ d v a (j p)) p ⟨hp, hj p⟩)
      (units a p hp).2 (units (j p) p (hj p)).1
  have lift (v : ↥(L.hyperplaneSections σ d)) :
      w v ∈ HyperplaneGerms.localLifts k R constants G d := by
    intro p
    refine ⟨U (j p), hop _, hj p, (L.chartLift σ (j p) (v.val (j p))).val * L.H (j p) ^ d,
      fun q hq => ⟨?_, hdiff v (j p) q hq⟩⟩
    exact twist_regular (R q) d _ _ _ (hg q)
      ((eqv (j p) _).mp (L.chartLift σ (j p) (v.val (j p))).property q hq)
      (units (j p) q hq).1
  let φ := ((HyperplaneGerms.vanishing k R constants G d).mkQ.comp w).codRestrict
    (HyperplaneGerms.sections k R constants G d) (fun v => ⟨w v, lift v, rfl⟩)
  refine ⟨φ, ?_⟩
  apply injective_of_trivial_kernel (k := k) (V := ↥(L.hyperplaneSections σ d))
    (W := ↥(HyperplaneGerms.sections k R constants G d)) φ
  intro v hv
  have hz : (HyperplaneGerms.vanishing k R constants G d).mkQ (w v) = 0 :=
    congrArg (fun z : ↥(HyperplaneGerms.sections k R constants G d) => z.val) hv
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  apply Subtype.ext
  funext a
  apply L.chartLift_zero σ hσ a
  apply (eqv a _).mpr
  intro p hp
  refine twist_zero (R p) d _ _ _ (L.H_ne a) (hg p) ?_ (units a p hp).2 (units a p hp).1
  have he := (R p).sub_mem (hz p) (hdiff v a p hp)
  rwa [sub_div, sub_mul, sub_sub_cancel] at he

theorem hyperplane_bound_of_germs (n : ℕ) (hilbert : HyperplaneGerms.Hilbert k R constants G n) :
    (∀ d, FiniteDimensional k ↥(L.hyperplaneSections σ d)) ∧
      ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
        (Module.finrank k ↥(L.hyperplaneSections σ d) : ℝ) ≤ P.eval (d : ℝ) := by
  obtain ⟨finite, P, degree, start, eval⟩ := hilbert
  have inj := L.hyperplane_injection σ R constants G U hσ hg hop cover eqv overlap units
  refine ⟨fun d => ?_, P, degree, start, fun d hd => ?_⟩
  · let := finite d
    obtain ⟨φ, hφ⟩ := inj d
    exact Module.Finite.of_injective φ hφ
  · let := finite d
    obtain ⟨φ, hφ⟩ := inj d
    rw [← eval d hd]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hφ)

end
end Q473.Height.LineAtlas
