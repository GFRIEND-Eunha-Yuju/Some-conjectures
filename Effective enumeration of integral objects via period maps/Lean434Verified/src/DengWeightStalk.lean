import DengSNCBasis

/-! # The local module of zero-weight sections

Take germs of vector-valued functions on the punctured open. Membership in
weight zero requires a representative holomorphic on the complement near the
centre, satisfying the growth condition at **all** nearby centres. The
neighbourhood of the growth estimate may depend on the centre and exponent.
Scalars are actual germs in the analytic local ring, acting by restriction. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s t : OffOn D U → κ → ℂ}

/-- Restriction of analytic germs to the punctured open. -/
def punctureHom (D : Set Y.X) (y : Y.ratPt) (U : Set Y.ratPt) :
    HolOs y →+* Germ (punctOn D y U) ℂ where
  toFun a := ↑(fun p : OffOn D U => a.rep p.val.val)
  map_zero' := by
    rw [← Germ.coe_zero]; apply Germ.coe_eq.mpr
    apply ((punct_nhds D y).comp (punctOn_val D y U)).eventually
      (p := fun z => (0 : HolOs y).rep z = 0)
    apply (holGerm_eq_iff (HolOs.holAt_rep _) regAt_const).mp
    simp
  map_one' := by
    rw [← Germ.coe_one]; apply Germ.coe_eq.mpr
    apply ((punct_nhds D y).comp (punctOn_val D y U)).eventually
      (p := fun z => (1 : HolOs y).rep z = 1)
    apply (holGerm_eq_iff (HolOs.holAt_rep _) regAt_const).mp
    simp
  map_add' a b := by
    rw [← Germ.coe_add]; apply Germ.coe_eq.mpr
    have he : (a+b).rep =ᶠ[𝓝 y] fun z => a.rep z + b.rep z := by
      apply (holGerm_eq_iff (HolOs.holAt_rep _) (a.holAt_rep.add b.holAt_rep)).mp
      rw [holGerm_add a.holAt_rep b.holAt_rep]; simp
    exact ((punct_nhds D y).comp (punctOn_val D y U)).eventually he
  map_mul' a b := by
    rw [← Germ.coe_mul]; apply Germ.coe_eq.mpr
    have he : (a*b).rep =ᶠ[𝓝 y] fun z => a.rep z * b.rep z := by
      apply (holGerm_eq_iff (HolOs.holAt_rep _) (a.holAt_rep.mul b.holAt_rep)).mp
      rw [holGerm_mul a.holAt_rep b.holAt_rep]; simp
    exact ((punct_nhds D y).comp (punctOn_val D y U)).eventually he

/-- Restricting scalars does not identify distinct holomorphic germs. -/
theorem punctureHom_injective (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U) :
    Function.Injective (punctureHom D y U) := by
  intro a b he
  have ht := ((punct_nhds D y).comp (punctOn_val D y U))
  let f (p : OffOn D U) := b.rep p.val.val
  have hf : ∀ᶠ p in punctOn D y U, HolAt f p := by
    filter_upwards [ht.eventually b.holAt_rep.eventually] with p hp
    exact hp.comp (hol_val_val p)
  have hb : ∀ q : Equation D y, ∃ ε C : ℝ, ε < 1 ∧ 0 < C ∧
      ∀ᶠ p in punctOn D y U, ‖f p‖ ≤ C * q.radius p.val.val ^ (-ε) := by
    intro q
    refine ⟨0, ‖b.rep y‖ + 1, zero_lt_one, by positivity, ?_⟩
    filter_upwards [ht.eventually (b.holAt_rep.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _)))] with p hp
    simpa [f] using hp.le
  exact (existsUnique_offOn_snc hD hU hy hf hb).unique
    (Germ.coe_eq.mp he) (Eventually.of_forall fun _ => rfl)

/-- The neighbourhood condition is imposed on a single representative, not
on a sequence of functions that may change with the point or exponent. -/
def WeightNear (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p)
    (y : Y.ratPt) (s : OffOn D U → κ → ℂ) : Prop :=
  (∀ᶠ p in punctOn D y U, ∀ k, HolAt (fun q => s q k) p) ∧
    ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, Slow (punctOn D z U)
      (fun p => a.radius p.val.val) (fun p => ‖m p (s p)‖)

theorem ZeroWeight.near (hs : ZeroWeight m s) (hU : U ∈ 𝓝 y) : WeightNear m y s := by
  refine ⟨Eventually.of_forall fun p k => hs.hol k p, ?_⟩
  filter_upwards [hU] with z hz using hs.slow z hz

theorem WeightNear.add (hs : WeightNear m y s) (ht : WeightNear m y t) :
    WeightNear m y (s+t) := by
  constructor
  · filter_upwards [hs.1, ht.1] with p hp hq k using (hp k).add (hq k)
  filter_upwards [hs.2, ht.2] with z hz hz' a
  apply ((hz a).add (hz' a)).mono
  filter_upwards with p
  rw [Pi.add_apply, map_add]; exact norm_add_le _ _

theorem WeightNear.smul (hs : WeightNear m y s) (a : HolOs y) :
    WeightNear m y ((fun p : OffOn D U => a.rep p.val.val) • s) := by
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hs.1, ht.eventually a.holAt_rep.eventually] with p hp ha k
    exact (ha.comp (hol_val_val p)).mul (hp k)
  filter_upwards [hs.2, a.holAt_rep.eventually] with z hz ha b
  have ht := (punct_nhds D z).comp (punctOn_val D z U)
  simp only [Pi.smul_apply', map_smul, norm_smul]
  exact (hz b).bounded_mul (B := ‖a.rep z‖ + 1) (by positivity)
    (((ha.continuousAt.tendsto.comp ht).norm.eventually_lt_const (lt_add_one _)).mono
      fun _ h => h.le) (Eventually.of_forall fun _ => norm_nonneg _)

/-- Use the action of the analytic local ring via restriction. -/
scoped instance puncturedModule : Module (HolOs y) (Germ (punctOn D y U) (κ → ℂ)) :=
  Module.compHom _ (punctureHom D y U)

/-- The zero-weight module at `y` in a trivialisation over the complement. -/
def weightStalk (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (y : Y.ratPt) :
    Submodule (HolOs y) (Germ (punctOn D y U) (κ → ℂ)) where
  carrier := {g | ∃ s, WeightNear m y s ∧ (↑s : Germ (punctOn D y U) (κ → ℂ)) = g}
  zero_mem' := by
    refine ⟨0, ⟨Eventually.of_forall fun _ _ => regAt_const, ?_⟩, Germ.coe_zero⟩
    filter_upwards with z a ε _
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with p
    simp only [Pi.zero_apply, map_zero, norm_zero, one_mul]
    exact Real.rpow_nonneg (norm_nonneg _) _
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, hs.add ht, Germ.coe_add _ _⟩
  smul_mem' := by
    rintro a _ ⟨s, hs, rfl⟩
    exact ⟨_, hs.smul a, Germ.coe_smul' _ _⟩

#print axioms punctureHom_injective
#print axioms weightStalk
end Positive.Active.Deng
end
