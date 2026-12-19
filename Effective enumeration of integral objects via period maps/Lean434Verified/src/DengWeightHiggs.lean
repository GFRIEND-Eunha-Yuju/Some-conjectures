import DengWeightMap
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Deng (6.4): local action on zero-weight germs

In a log coframe, each coefficient of the Higgs field acts on the complement.
The analytic input is holomorphic matrix entries and a uniform-in-the-vector
estimate in the two varying metrics, at every nearby centre. We do not assume
that the operator preserves zero weight or that either metric extends.
The estimates for an actual variation and the choice of log coframe are external.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ τ : Type*}
  {V W P : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  [∀ p, SeminormedAddCommGroup (P p)] [∀ p, NormedSpace ℂ (P p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {l : (p : OffOn D U) → (τ → ℂ) →ₗ[ℂ] P p}
  {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {B : OffOn D U → (κ → ℂ) →ₗ[ℂ] (τ → ℂ)}
  {s : OffOn D U → ι → ℂ}

/-- Pointwise action descends to all punctured germs. The scalar action is
restriction from the full analytic local ring, not just multiplication by constants. -/
def puncturedAction (y : Y.ratPt) (A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    Germ (punctOn D y U) (ι → ℂ) →ₗ[HolOs y] Germ (punctOn D y U) (κ → ℂ) where
  toFun := Germ.map₂ (fun (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) v => L v) ↑A
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' ?_
    intro u v
    change (↑(fun p => A p (u p + v p)) : Germ (punctOn D y U) (κ → ℂ)) =
      ↑(fun p => A p (u p) + A p (v p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p => map_add (A p) _ _)
  map_smul' a g := by
    refine Germ.inductionOn g ?_
    intro u
    change (↑(fun p => A p (a.rep p.val.val • u p)) : Germ (punctOn D y U) (κ → ℂ)) =
      ↑(fun p => a.rep p.val.val • A p (u p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p => map_smul (A p) _ _)

theorem puncturedAction_apply (y : Y.ratPt) (A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (s : OffOn D U → ι → ℂ) :
    puncturedAction y A ↑s = ↑(fun p => A p (s p)) := rfl

/-- It suffices to split a requested exponent equally between two estimates. -/
private theorem half_bound {r ε C K u v w : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hw : w ≤ K * r ^ (-(ε / 2)) * v) (hv : v ≤ C * r ^ (-(ε / 2)) * u) :
    w ≤ K * C * r ^ (-ε) * u := by
  refine (hw.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_
  rw [← mul_assoc, mul_mul_mul_comm K _ C _, ← Real.rpow_add hr,
    show -(ε / 2) + -(ε / 2) = -ε by ring]

/-- Bounds for sufficiently small positive exponents suffice. Away from the
boundary the radius need not be at most one, so use its local upper bound. -/
theorem Slow.offOn_of_small (hD : IsClosed D) (a : Equation D y) {f : OffOn D U → ℝ}
    {η : ℝ} (hη : 0 < η) (hf : ∀ δ : ℝ, 0 < δ → δ < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p in punctOn D y U, f p ≤ C * a.radius p.val.val ^ (-δ)) :
    Slow (punctOn D y U) (fun p => a.radius p.val.val) f := by
  intro ε hε
  let δ := min ε (η / 2)
  obtain ⟨C, hC, hc⟩ := hf δ (lt_min hε (half_pos hη))
    ((min_le_right _ _).trans_lt (half_lt_self hη))
  have hd : 0 ≤ ε - δ := sub_nonneg.mpr (min_le_left _ _)
  have hr : 0 < a.radius y + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have ha : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
  have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
  refine ⟨C * (a.radius y + 1) ^ (ε - δ), mul_pos hC (Real.rpow_pos_of_pos hr _), ?_⟩
  have ht := punctOn_val D y U
  filter_upwards [hc, ht.eventually ((punct_val D y).eventually (a.pos hD)),
    ht.eventually ((punct_nhds D y).eventually hu)] with p hp hp0 hpu
  rw [mul_assoc]
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have he := Real.rpow_le_rpow hp0.le hpu.le hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp0.le (-ε)))
  rw [← Real.rpow_add hp0, show ε - δ + -ε = -δ by ring]

variable [DecidableEq ι]

/-- One coefficient in a logarithmic coframe. The constant and punctured
neighbourhood may depend on the centre, equation and exponent, but not on `v`. -/
structure HiggsNear (m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p)
    (n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p) (y : Y.ratPt)
    (A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop where
  hol : ∀ᶠ p in punctOn D y U, ∀ i k, HolAt (fun q => A q (Pi.single i 1) k) p
  growth : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punctOn D z U, ∀ v,
      ‖n p (A p v)‖ ≤ C * a.radius p.val.val ^ (-ε) * ‖m p v‖

/-- A slowly growing operator norm in the metric fibres gives the required
estimate when the coordinate matrices represent those operators. -/
theorem HiggsNear.of_opNorm (T : (p : OffOn D U) → V p →L[ℂ] W p)
    (ha : ∀ᶠ p in punctOn D y U, ∀ i k, HolAt (fun q => A q (Pi.single i 1) k) p)
    (he : ∀ᶠ p in punctOn D y U, ∀ v, n p (A p v) = T p (m p v))
    (ht : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, Slow (punctOn D z U)
      (fun p => a.radius p.val.val) (fun p => ‖T p‖)) : HiggsNear m n y A := by
  refine ⟨ha, ?_⟩
  have he' : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, ∀ v, n p (A p v) = T p (m p v) := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at he ⊢
    exact eventually_nhds_nhdsWithin.mpr he
  filter_upwards [he', ht] with z hz hs a ε hε
  obtain ⟨C, hC, hb⟩ := hs a ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hz, hb] with p hp h v
  rw [hp v]
  exact ((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- For a metric operator it is enough to choose just one equation and a
positive exponent cutoff at each nearby centre. Neither choice need be uniform. -/
theorem HiggsNear.of_small_opNorm (hD : IsClosed D) (T : (p : OffOn D U) → V p →L[ℂ] W p)
    (ha : ∀ᶠ p in punctOn D y U, ∀ i k, HolAt (fun q => A q (Pi.single i 1) k) p)
    (he : ∀ᶠ p in punctOn D y U, ∀ v, n p (A p v) = T p (m p v))
    (ht : ∀ᶠ z in 𝓝 y, ∃ (a : Equation D z) (η : ℝ), 0 < η ∧
      ∀ δ : ℝ, 0 < δ → δ < η → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ p in punctOn D z U, ‖T p‖ ≤ C * a.radius p.val.val ^ (-δ)) :
    HiggsNear m n y A := by
  apply HiggsNear.of_opNorm T ha he
  filter_upwards [ht] with z hz b
  obtain ⟨a, η, hη, hb⟩ := hz
  exact (Slow.offOn_equation_iff hD a b _).mp (Slow.offOn_of_small hD a hη hb)

variable [Fintype ι]

private theorem hol_matrix_apply {p : OffOn D U}
    (ha : ∀ i k, HolAt (fun q => A q (Pi.single i 1) k) p)
    (hs : ∀ i, HolAt (fun q => s q i) p) (k : κ) : HolAt (fun q => A q (s q) k) p := by
  have he : (fun q => A q (s q) k) = fun q => ∑ i, s q i * A q (Pi.single i 1) k := by
    funext q
    have h : ∑ i, s q i • (Pi.single i 1 : ι → ℂ) = s q := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg (fun v => A q v k) h.symm).trans (by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])
  rw [he]
  exact RegAt.sum (f := fun i q => s q i * A q (Pi.single i 1) k)
    fun i _ => (hs i).mul (ha i k)

/-- Apply the estimates to the *same* representative at all nearby centres. -/
theorem HiggsNear.apply (hA : HiggsNear m n y A) (hD : IsClosed D) (hs : WeightNear m y s) :
    WeightNear n y (fun p => A p (s p)) := by
  constructor
  · filter_upwards [hA.hol, hs.1] with p ha hp using hol_matrix_apply ha hp
  filter_upwards [hA.growth, hs.2] with z ha hz a ε hε
  obtain ⟨K, hK, hk⟩ := ha a (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hc⟩ := hz a (ε / 2) (half_pos hε)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  have hr := (punctOn_val D z U).eventually ((punct_val D z).eventually (a.pos hD))
  filter_upwards [hk, hc, hr] with p hp hp' hrp
  simpa only [mul_one] using half_bound (ε := ε) (u := 1) (C := C) hrp hK (hp (s p))
    (by simpa only [mul_one] using hp')

/-- The local action in one logarithmic direction of (6.4). -/
def weightHiggs (hD : IsClosed D) (hA : HiggsNear m n y A) :
    weightStalk m y →ₗ[HolOs y] weightStalk n y :=
  ((puncturedAction y A).comp (weightStalk m y).subtype).codRestrict (weightStalk n y) (by
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨_, hA.apply hD hs, rfl⟩)

theorem weightHiggs_apply (hD : IsClosed D) (hA : HiggsNear m n y A) (g : weightStalk m y) :
    (weightHiggs hD hA g).val = puncturedAction y A g.val := rfl

theorem weightHiggs_rep (hD : IsClosed D) (hA : HiggsNear m n y A) (hs : WeightNear m y s) :
    (weightHiggs hD hA ⟨↑s, s, hs, rfl⟩).val = ↑(fun p => A p (s p)) := rfl

/-- Two operators which agree as punctured germs induce the same map. -/
theorem weightHiggs_congr {A' : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hD : IsClosed D) (hA : HiggsNear m n y A) (hA' : HiggsNear m n y A')
    (he : A =ᶠ[punctOn D y U] A') : weightHiggs hD hA = weightHiggs hD hA' := by
  apply LinearMap.ext
  rintro ⟨_, s, hs, rfl⟩
  apply Subtype.ext
  rw [weightHiggs_rep hD hA hs, weightHiggs_rep hD hA' hs]
  exact Germ.coe_eq.mpr (he.mono fun p hp => congrArg (fun L => L (s p)) hp)

/-- The action carries a frame expansion to the expansion in the image sections.
No independence or surjectivity of either frame map is needed. -/
theorem weightHiggs_weightMap {J : Type*} [Fintype J] {v : J → OffOn D U → ι → ℂ}
    (hD : IsClosed D) (hA : HiggsNear m n y A) (hv : ∀ j, WeightNear m y (v j)) :
    (weightHiggs hD hA).comp (weightMap hv) = weightMap (fun j => hA.apply hD (hv j)) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  rw [LinearMap.comp_apply, weightHiggs_apply, weightMap_apply, puncturedAction_apply,
    weightMap_apply]
  apply Germ.coe_eq.mpr
  filter_upwards with p
  simp only [map_sum, map_smul]

section Composition
variable [DecidableEq κ] [Fintype κ]

omit [Fintype ι] in
/-- The two coefficient estimates imply the estimate for their composite. -/
theorem HiggsNear.comp (hB : HiggsNear n l y B) (hA : HiggsNear m n y A) (hD : IsClosed D) :
    HiggsNear m l y (fun p => (B p).comp (A p)) := by
  constructor
  · filter_upwards [hB.hol, hA.hol] with p hb ha i
    exact hol_matrix_apply (s := fun q => A q (Pi.single i 1)) hb (ha i)
  filter_upwards [hB.growth, hA.growth] with z hb ha a ε hε
  obtain ⟨K, hK, hk⟩ := hb a (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hc⟩ := ha a (ε / 2) (half_pos hε)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  have hr := (punctOn_val D z U).eventually ((punct_val D z).eventually (a.pos hD))
  filter_upwards [hk, hc, hr] with p hp hp' hrp v
  exact half_bound hrp hK (hp (A p v)) (hp' v)

theorem weightHiggs_comp (hD : IsClosed D) (hB : HiggsNear n l y B) (hA : HiggsNear m n y A) :
    (weightHiggs hD hB).comp (weightHiggs hD hA) = weightHiggs hD (hB.comp hA hD) := by
  apply LinearMap.ext
  rintro ⟨_, s, hs, rfl⟩
  rfl

/-- In consecutive grades, equality of the two orders of contraction on the
punctured germ suffices. Integrability of a particular field is not assumed globally. -/
theorem weightHiggs_comm {A' : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    {B' : OffOn D U → (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (hD : IsClosed D)
    (hA : HiggsNear m n y A) (hB : HiggsNear n l y B)
    (hA' : HiggsNear m n y A') (hB' : HiggsNear n l y B')
    (he : ∀ᶠ p in punctOn D y U, (B p).comp (A p) = (B' p).comp (A' p)) :
    (weightHiggs hD hB).comp (weightHiggs hD hA) =
      (weightHiggs hD hB').comp (weightHiggs hD hA') := by
  rw [weightHiggs_comp, weightHiggs_comp]
  exact weightHiggs_congr hD _ _ he
end Composition

section LogCoframe
variable {I : Type*} [Fintype I] [DecidableEq I]
  {F : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- Assemble the coefficients of (6.4) in a chosen finite log coframe. The free
factor models the log cotangent stalk in that coframe, not a global trivialisation. -/
def weightHiggsTensor (hD : IsClosed D) (hF : ∀ i, HiggsNear m n y (F i)) :
    weightStalk m y →ₗ[HolOs y] weightStalk n y ⊗[HolOs y] (I → HolOs y) :=
  (TensorProduct.piScalarRight (HolOs y) (HolOs y) (weightStalk n y) I).symm.toLinearMap.comp
    (LinearMap.pi (fun i => weightHiggs hD (hF i)))

theorem weightHiggsTensor_component (hD : IsClosed D) (hF : ∀ i, HiggsNear m n y (F i))
    (g : weightStalk m y) (i : I) :
    TensorProduct.piScalarRight (HolOs y) (HolOs y) (weightStalk n y) I
      (weightHiggsTensor hD hF g) i = weightHiggs hD (hF i) g := by
  let e := TensorProduct.piScalarRight (HolOs y) (HolOs y) (weightStalk n y) I
  exact congrFun (e.apply_symm_apply (fun j => weightHiggs hD (hF j) g)) i
end LogCoframe

#print axioms HiggsNear.of_opNorm
#print axioms HiggsNear.of_small_opNorm
#print axioms HiggsNear.apply
#print axioms weightHiggs
#print axioms weightHiggs_weightMap
#print axioms weightHiggs_comp
#print axioms weightHiggs_comm
#print axioms weightHiggsTensor_component
end Positive.Active.Deng
end
