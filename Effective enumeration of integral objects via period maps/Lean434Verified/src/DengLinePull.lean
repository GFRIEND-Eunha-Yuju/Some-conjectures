import DengDominance
import DengActivePull

/-! # Pulling back a line subsheaf without flatness, for Deng (6.6)

On a local line generator a nonzero coordinate remains nonzero under an
injective change of domains. This tests the actual base-changed map; it is
not necessary that the section be nowhere vanishing. For the analytic rings
injectivity follows from a single étale point anywhere on the sheet.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {R S L M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

/-- The pointwise non-vanishing of a local generator is not required. -/
theorem baseChange_line_injective [IsDomain S] [Module.Free R M]
    (hi : Function.Injective (algebraMap R S)) (l : R ≃ₗ[R] L)
    {f : L →ₗ[R] M} (hf : f ≠ 0) : Function.Injective (f.baseChange S) := by
  have h : f (l 1) ≠ 0 := by
    intro h
    have he : f.comp l.toLinearMap = 0 := LinearMap.ext_ring h
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := l.surjective x
    exact DFunLike.congr_fun he r
  let b := Module.Free.chooseBasis R M
  obtain ⟨j,hj⟩ : ∃ j, b.coord j (f (l 1)) ≠ 0 := by
    by_contra! hh
    apply h
    rw [b.ext_elem_iff, map_zero]
    exact hh
  have hn : algebraMap R S (b.coord j (f (l 1))) ≠ 0 := by
    rw [← map_zero (algebraMap R S)]
    exact hi.ne hj
  have all (x : S ⊗[R] L) : ∃ r : S, x = r ⊗ₜ[R] l 1 := by
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      obtain ⟨a, rfl⟩ := l.surjective y
      refine ⟨a • r, ?_⟩
      rw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r+s, (TensorProduct.add_tmul _ _ _).symm⟩
  intro x y hxy
  obtain ⟨r, rfl⟩ := all x
  obtain ⟨s, rfl⟩ := all y
  have e := congrArg (fun t => TensorProduct.AlgebraTensorModule.rid R S S
      ((b.coord j).baseChange S t)) hxy
  simp only [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.smul_def] at e
  rw [mul_left_cancel₀ hn e]
end Algebra

section Stalk
variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {μ : Z ⟶ Y} {y : Y.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}

/-- Freeness is a conclusion here, not a property imposed on the extension. -/
theorem weightStalk_free (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hv : ∀ j, ZeroWeight m (v j))
    (hd : ∀ᶠ p in punctOn D y U, ∀ j k, d j p (m p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ C * a.radius p.val.val ^ (-α)) :
    Module.Free (HolOs y) (weightStalk m y) := by
  let h := fun j => (hv j).near (hU.mem_nhds hy)
  apply Module.Free.of_equiv (LinearEquiv.ofBijective (weightMap h)
    ⟨weightMap_injective hD hU hy h ?_, weightMap_surjective hD hU hy a hv hd hb⟩)
  filter_upwards [hd] with p hp
  apply Fintype.linearIndependent_iff.mpr
  intro u hu j
  have he := congrArg (m p) hu
  simp only [map_sum, map_smul, map_zero] at he
  rw [← dualFrame_eval (v := fun k => m p (v k p)) (d := fun k => d k p) hp u j,
    he, map_zero]

/-- In particular a line visible as a nonzero morphism of germs downstairs
remains a line in the tensor pullback at *every* point of a smooth sheet. -/
theorem line_pull_injective [IrreducibleSpace Z.X] [Smooth Z.π] [Smooth Y.π]
    (he : ∃ p, μ.hom.EtaleAt p) (z : Z.ratPt) (hD : SNC Y.π D) (hU : IsOpen U)
    (hy : μ.pt z ∈ U) (a : Equation D (μ.pt z)) (hv : ∀ j, ZeroWeight m (v j))
    (hd : ∀ᶠ p in punctOn D (μ.pt z) U, ∀ j k, d j p (m p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ p in punctOn D (μ.pt z) U,
      ‖d j p‖ ≤ C * a.radius p.val.val ^ (-α))
    {L : Type*} [AddCommGroup L] [Module (HolOs (μ.pt z)) L]
    (l : HolOs (μ.pt z) ≃ₗ[HolOs (μ.pt z)] L)
    {f : L →ₗ[HolOs (μ.pt z)] weightStalk m (μ.pt z)} (hf : f ≠ 0) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    Function.Injective (f.baseChange (HolOs z)) := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  let _ := weightStalk_free hD hU hy a hv hd hb
  exact baseChange_line_injective (S := HolOs z) (localPull_injective he z) l hf
end Stalk

#print axioms baseChange_line_injective
#print axioms weightStalk_free
#print axioms line_pull_injective
end Positive.Active.Deng
end
