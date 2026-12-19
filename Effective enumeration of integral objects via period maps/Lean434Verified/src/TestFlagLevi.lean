import PMKerGram42

/-! Transport the first jet of a tensor column to a horizontal flag.  Only the
fixed realisation is differentiated; `SatPositive` handles the moving metric. -/
noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 1940

namespace Positive.Active.Deng.TensorFlag43
open Higgs.Plucker HodgeAdapter TensorGrading GradeDet SatSingular GraphReadChart
variable {ι V W : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {M' : Model W} {a : ℕ} {k : ℤ}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- Analyticity is tested in the algebraic dual. No topology on the tensor
product is needed. -/
private theorem analytic_read {T : Type} [AddCommGroup T] [Module ℂ T]
    (e : T ≃ₗ[ℂ] W) {v : ℂ → T}
    (ha : ∀ l : Dual ℂ T, AnalyticAt ℂ (fun t ↦ l (v t)) 0) :
    AnalyticAt ℂ (fun t ↦ e (v t)) 0 := by
  let b := finBasis ℂ W
  have he : (fun t ↦ e (v t)) = fun t ↦ ∑ j, b.coord j (e (v t)) • b j := by
    funext t
    exact (b.sum_repr (e (v t))).symm
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦
    (ha ((b.coord j).comp e.toLinearMap)).smul analyticAt_const

/-- The first jet computed by scalar probes agrees with the ordinary derivative
in any fixed finite-dimensional realisation. -/
theorem fderiv_read (e : 𝕋 ≃ₗ[ℂ] W) {v : ℂ → 𝕋}
    (ha : ∀ l : Dual ℂ 𝕋, AnalyticAt ℂ (fun t ↦ l (v t)) 0) (u : ℂ) :
    fderiv ℂ (fun t ↦ e (v t)) 0 u = e (tensorFDeriv (ι := ι) (V := V) v 0 u) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  change _ = (l.comp e.toLinearMap) (tensorFDeriv v 0 u)
  rw [tensorFDeriv_probe (v := v) (fun b ↦ (ha b).differentiableAt)]
  exact (DFunLike.congr_fun (l.toContinuousLinearMap.hasFDerivAt.comp 0
    (analytic_read e ha).differentiableAt.hasFDerivAt).fderiv u).symm

variable {U : ℂ → Flag M'} {F : ℂ → Flag M}

/-- Equality of the actual matrices, not just their determinant norms. -/
theorem gram_eq_read (e : 𝕋 ≃ₗ[ℂ] W)
    (hQ : ∀ t p (v : 𝕋), (U t).Q p (e v) = e ((total ι (F t)).proj p v))
    (hpair : ∀ t p (v w : 𝕋), w ∈ (total ι (F t)).piece p →
      inner ℂ (tensorHodgeCoords (F t) ι v) (tensorHodgeCoords (F t) ι w) =
        (sg p : ℂ) * M'.h (e v) (e w))
    (k : ℤ) (v : Fin a → ℂ → 𝕋) (t : ℂ) :
    Matrix.gram ℂ (fun i ↦ tensorHodgeCoords (F t) ι ((total ι (F t)).proj k (v i t))) =
      SatPositive.gram U k (fun i z ↦ e (v i z)) t := by
  ext i j
  rw [Matrix.gram_apply, SatPositive.gram, Matrix.of_apply, hQ, hQ]
  exact hpair t k _ _ ((total ι (F t)).proj_mem k _)

/-- For projected nondegeneracy only the derivative needs to be pure at zero:
`lowering_section` already projects the central value. -/
theorem contact_of_projected_gram (e : 𝕋 ≃ₗ[ℂ] W)
    (hU : Horizontal (fun t ↦ (U t).fil) 0)
    (hfil : ∀ t p, (U t).fil p = ((total ι (F t)).step p).map e.toLinearMap)
    (hQ : ∀ t p (v : 𝕋), (U t).Q p (e v) = e ((total ι (F t)).proj p v))
    (hpair : ∀ t p (v w : 𝕋), w ∈ (total ι (F t)).piece p →
      inner ℂ (tensorHodgeCoords (F t) ι v) (tensorHodgeCoords (F t) ι w) =
        (sg p : ℂ) * M'.h (e v) (e w))
    (v : Fin a → ℂ → 𝕋)
    (ha : ∀ i, ∀ l : Dual ℂ 𝕋, AnalyticAt ℂ (fun t ↦ l (v i t)) 0)
    (hd : ∀ i, tensorFDeriv (ι := ι) (V := V) (v i) 0 1 ∈ (total ι (F 0)).piece k)
    (hm : ∀ᶠ t in 𝓝 0, ∀ i, v i t ∈ (total ι (F t)).step k)
    (hdet : (Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F 0) ι ((total ι (F 0)).proj k (v i 0)))).det ≠ 0) :
    Contact (fun t ↦ Real.log ‖(Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F t) ι ((total ι (F t)).proj k (v i t)))).det‖) := by
  let u := fun i t ↦ e (v i t)
  have hs (i) : IsSection (fun t ↦ (U t).fil) 0 k (u i) := by
    refine ⟨analytic_read e (ha i), ?_⟩
    filter_upwards [hm] with t ht
    rw [hfil]
    exact ⟨v i t, ht i, rfl⟩
  have hk (i) : lowering U 0 1 ((U 0).Q k (u i 0)) = 0 := by
    rw [lowering_section (F := U) hU (hs i) 1]
    dsimp only [u]
    rw [fderiv_read e (ha i), hQ, (total ι (F 0)).proj_piece (k-1) k _ (hd i),
      ite_eq_right (by omega), map_zero]
  have hg := gram_eq_read e hQ hpair k v
  rw [hg 0] at hdet
  obtain ⟨b, hb, hlim⟩ := SatPositive.levi_of_sections (F := U) (u := u) hU hs hdet hk
  simp only [hg]
  exact Contact.of_limit hb hlim

/-- Pure-centre variant for the columns from `degree_kernel_disc_jet`:
nondegeneracy may equivalently be tested before projection at zero. -/
theorem contact_of_disc_jet (e : 𝕋 ≃ₗ[ℂ] W)
    (hU : Horizontal (fun t ↦ (U t).fil) 0)
    (hfil : ∀ t p, (U t).fil p = ((total ι (F t)).step p).map e.toLinearMap)
    (hQ : ∀ t p (v : 𝕋), (U t).Q p (e v) = e ((total ι (F t)).proj p v))
    (hpair : ∀ t p (v w : 𝕋), w ∈ (total ι (F t)).piece p →
      inner ℂ (tensorHodgeCoords (F t) ι v) (tensorHodgeCoords (F t) ι w) =
        (sg p : ℂ) * M'.h (e v) (e w))
    (v : Fin a → ℂ → 𝕋)
    (ha : ∀ i, ∀ l : Dual ℂ 𝕋, AnalyticAt ℂ (fun t ↦ l (v i t)) 0)
    (h0 : ∀ i, v i 0 ∈ (total ι (F 0)).piece k)
    (hd : ∀ i, tensorFDeriv (ι := ι) (V := V) (v i) 0 1 ∈ (total ι (F 0)).piece k)
    (hm : ∀ᶠ t in 𝓝 0, ∀ i, v i t ∈ (total ι (F t)).step k)
    (hdet : (Matrix.gram ℂ (fun i ↦ tensorHodgeCoords (F 0) ι (v i 0))).det ≠ 0) :
    Contact (fun t ↦ Real.log ‖(Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F t) ι ((total ι (F t)).proj k (v i t)))).det‖) := by
  apply contact_of_projected_gram e hU hfil hQ hpair v ha hd hm
  have hp (i) : (total ι (F 0)).proj k (v i 0) = v i 0 :=
    ((total ι (F 0)).proj_piece k k _ (h0 i)).trans (ite_eq_left rfl)
  simpa only [hp] using hdet

#print axioms contact_of_projected_gram
#print axioms contact_of_disc_jet
end Positive.Active.Deng.TensorFlag43
end
