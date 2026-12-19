import DengExtraDense
import DengExtraFrame
import DengExtraHiggs

/-! # Canonical comparison between two boundaries, on analytic stalks

Restriction is intrinsic. The auxiliary dual frame is used solely to prove
surjectivity. In particular neither the result on a representative nor the
compatibility of the inverse with coefficient operators involves that frame.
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
  {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {v : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}

/-- The comparison with the full-boundary extension is uniquely characterized
by the restriction formula on *all* germs, not merely on a local basis. -/
theorem weightExtra_equiv (i : D ⊆ E) (hE : SNC Y.π E) (hc : (boundaryIdeal D).IsCartier)
    (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y) (hv : ∀ j, ZeroWeight m (v j))
    (hd : ∀ᶠ p in punctOn D y U, ∀ j k, d j p (m p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    ∃! e : weightStalk m y ≃ₗ[HolOs y]
        weightStalk (V := fun p => V (OffOn.forget i p)) (extraMetric i m) y,
      ∀ g, (e g).val = g.val.compTendsto _ (punctOn_forget i y U) := by
  refine ⟨LinearEquiv.ofBijective (weightExtra m y i hE.isClosed hc)
    ⟨weightExtra_injective i hE hc hU, weightExtra_surjective i hE hc hU hy a hv hd hb⟩,
    fun _ => rfl, ?_⟩
  exact fun _ he => LinearEquiv.ext fun g => Subtype.ext (he g)

omit [Fintype ι] [DecidableEq ι] in
/-- A germ on the full complement determines the only possible extension
thereof, with equality tested on the punctured representatives. -/
theorem weightExtra_extend_iff (i : D ⊆ E)
    (e : weightStalk m y ≃ₗ[HolOs y]
      weightStalk (V := fun p => V (OffOn.forget i p)) (extraMetric i m) y)
    (he : ∀ g, (e g).val = g.val.compTendsto _ (punctOn_forget i y U))
    {s : OffOn D U → ι → ℂ} (hs : WeightNear m y s)
    {t : OffOn E U → ι → ℂ} (ht : WeightNear (V := fun p => V (OffOn.forget i p))
      (extraMetric i m) y t) :
    e.symm ⟨↑t, t, ht, rfl⟩ = ⟨↑s, s, hs, rfl⟩ ↔ t =ᶠ[punctOn E y U] s ∘ OffOn.forget i := by
  rw [e.symm_apply_eq, Subtype.ext_iff, he]
  exact Germ.coe_eq

/-- The inverse comparisons intertwine the *actual* extended coefficient
operators. No information about either auxiliary frame is needed. -/
theorem weightExtra_extend_higgs {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hA : HiggsNear m n y A) (i : D ⊆ E) (hD : IsClosed D)
    (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier)
    (e : weightStalk m y ≃ₗ[HolOs y]
      weightStalk (V := fun p => V (OffOn.forget i p)) (extraMetric i m) y)
    (f : weightStalk n y ≃ₗ[HolOs y]
      weightStalk (V := fun p => W (OffOn.forget i p)) (extraMetric i n) y)
    (he : ∀ g, (e g).val = g.val.compTendsto _ (punctOn_forget i y U))
    (hf : ∀ g, (f g).val = g.val.compTendsto _ (punctOn_forget i y U)) :
    (weightHiggs hD hA).comp e.symm.toLinearMap =
      f.symm.toLinearMap.comp (weightHiggs hE (hA.extra i hE hc)) := by
  apply LinearMap.ext
  intro g
  obtain ⟨g, rfl⟩ := e.surjective g
  change weightHiggs hD hA (e.symm (e g)) = f.symm (weightHiggs hE (hA.extra i hE hc) (e g))
  rw [e.symm_apply_apply, eq_comm, f.symm_apply_eq]
  have he' : e g = weightExtra m y i hE hc g := Subtype.ext (he g)
  rw [he', weightHiggs_extra hA i hD hE hc]
  exact (Subtype.ext (hf _)).symm

#print axioms weightExtra_equiv
#print axioms weightExtra_extend_iff
#print axioms weightExtra_extend_higgs
end Positive.Active.Deng
end
