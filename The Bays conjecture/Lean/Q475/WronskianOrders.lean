import Q475.WronskianModel
import Q475.WronskianUniform
import Q475.WronskianLog
import Q475.WronskianLift
import Q475.WronskianStabilize

open Filter

namespace Q475

variable {n : ℕ} {ι : Type*}

/-- At a fixed prime divisor, the order vector of all coordinates is constant
on a member of the ultrafilter. -/
theorem fixed_order_vector
    (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (D : Derivation (algebraicClosure ℚ ℂ) F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : algebraicClosure ℚ ℂ,
      algebraMap (algebraicClosure ℚ ℂ) F b = z)
    (P : DivisorSystem (algebraicClosure ℚ ℂ) F)
    (V W : Submodule (algebraicClosure ℚ ℂ) F) (hV : V.FG) (hW : W.FG)
    (U : Ultrafilter ι) (x : ι → Fin n → ℂ) (y : ι → Fin n → F)
    (B : Finset (ExpBlock n)) (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (hmin : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, b.Minimal (graph (x a)))
    (hy : ∀ᶠ a in (U : Filter ι), ∀ i, (y a i : ℂ) = Complex.exp (x a i))
    (ha : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, ∀ u ∈ b.support, ∃ z ∈ V,
      (z : ℂ) = MvPolynomial.eval (x a) (b.coeff u))
    (hWlog : ∀ᶠ a in (U : Filter ι), ∀ u : Fin n → ℤ,
      D (∏ i, y a i ^ u i) / (∏ i, y a i ^ u i) ∈ W)
    (ν : F → ℤ) (hν : ν ∈ P.places) :
    ∃ v : Fin n → ℤ, ∀ᶠ a in (U : Filter ι), (fun i => ν (y a i)) = v := by
  classical
  apply eventually_orders_constant U B hspan (fun a i => ν (y a i))
  intro b hb u hu w hw
  obtain ⟨C, _, hC⟩ := wronskian_difference_bound (↥b.support) D hconst V W hV hW
    ν (P.sep ν hν) (P.sc ν hν) (P.div ν hν)
  refine ⟨C, ?_⟩
  filter_upwards [hmin, hy, ha, hWlog] with a hm hye hcoeff hlog
  have hne (i) : y a i ≠ 0 := by
    intro h
    have hz := hye i
    rw [h] at hz
    exact Complex.exp_ne_zero _ hz.symm
  obtain ⟨c, hc, hcV, hzero, hminimal⟩ :=
    lift_block F V b (x a) (hm b hb) (hcoeff b hb) (y a) hye
  have bound := hC c (fun t => ∏ i, y a i ^ t.val i) hc
    (fun t => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne i))
    hcV (fun t => hlog t.val) hzero hminimal ⟨u, hu⟩ ⟨w, hw⟩
  change |ν (∏ i, y a i ^ u i) - ν (∏ i, y a i ^ w i)| ≤ C at bound
  rw [wronskianOrder ν (P.div ν hν) _ hne u, wronskianOrder ν (P.div ν hν) _ hne w,
    ← Finset.sum_sub_distrib] at bound
  simpa only [sub_mul] using bound

end Q475
