import Q476.AlgoInterval
import Q476.GeomCertificate

/-! Multiplicative height from supplied intervals at all complex embeddings
and a rational finite factor. The enumeration certifies the input rows. -/

namespace Q476.Algo

open NumberField

variable {J : Type*} {d : ℕ}

def RatInterval.listMaximum (f : J → RatInterval) : List J → RatInterval
  | [] => RatInterval.constant 0
  | j :: rest => (f j).maximum (RatInterval.listMaximum f rest)

private noncomputable def realMaximum (value : J → ℝ) : List J → ℝ
  | [] => 0
  | j :: rest => max (value j) (realMaximum value rest)

private theorem listMaximum_encloses (f : J → RatInterval) (value : J → ℝ)
    (h : ∀ j, (f j).Encloses (value j)) (indices : List J) :
    (RatInterval.listMaximum f indices).Encloses (realMaximum value indices) := by
  induction indices with
  | nil =>
      simpa only [RatInterval.listMaximum, realMaximum, Rat.cast_zero] using
        RatInterval.constant_encloses 0
  | cons j rest ih =>
      rw [RatInterval.listMaximum, realMaximum]
      exact (h j).maximum ih

private theorem le_realMaximum (value : J → ℝ) (j : J) (indices : List J)
    (mem : j ∈ indices) : value j ≤ realMaximum value indices := by
  induction indices with
  | nil => simp at mem
  | cons i rest ih =>
      rw [realMaximum]
      rcases List.mem_cons.mp mem with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

theorem RatInterval.listMaximum_encloses_iSup [Finite J] [Nonempty J]
    (f : J → RatInterval) (value : J → ℝ) (h : ∀ j, (f j).Encloses (value j))
    (nonneg : ∀ j, 0 ≤ value j) (indices : List J) (cover : ∀ j, j ∈ indices) :
    (RatInterval.listMaximum f indices).Encloses (⨆ j, value j) := by
  have upper : ∀ l : List J, realMaximum value l ≤ ⨆ j, value j := by
    intro l
    induction l with
    | nil =>
        obtain ⟨j⟩ := ‹Nonempty J›
        exact Finite.le_ciSup_of_le j (nonneg j)
    | cons j rest ih =>
        rw [realMaximum]
        exact max_le (Finite.le_ciSup_of_le j le_rfl) ih
  have eq : realMaximum value indices = ⨆ j, value j :=
    le_antisymm (upper indices) (ciSup_le fun j => le_realMaximum value j indices (cover j))
  rw [← eq]
  exact listMaximum_encloses f value h indices

/-- Include both members of every nonreal pair. -/
def heightInterval (coordinates : List J) (sizes : Fin d → J → RatInterval)
    (finiteFactor : ℚ) : RatInterval :=
  (RatInterval.listProduct (fun i => RatInterval.listMaximum (sizes i) coordinates)
    (List.finRange d)).mul (RatInterval.constant finiteFactor)

variable {K : Type*} [Field K] [NumberField K]

private theorem prod_over_embeddings (value : InfinitePlace K → ℝ) :
    (∏ φ : K →+* ℂ, value (InfinitePlace.mk φ)) =
      ∏ v : InfinitePlace K, value v ^ v.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk
    (fun φ => value (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl ?_
  intro v _
  calc
    _ = ∏ _φ ∈ (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = v),
        value v := Finset.prod_congr rfl fun φ h => congrArg value (Finset.mem_filter.mp h).2
    _ = value v ^ v.mult := by
      rw [Finset.prod_const, InfinitePlace.card_filter_mk_eq]

variable [Finite J]

theorem exp_scaled_normalizedHeight (x : J → K) :
    Real.exp ((Module.finrank ℚ K : ℝ) * GeomPlaces.normalizedHeight x) =
      Height.mulHeight x := by
  have positive : (0 : ℝ) < Module.finrank ℚ K := by
    rw [← NumberField.totalWeight_eq_finrank]
    exact_mod_cast NumberField.totalWeight_pos K
  rw [GeomCertificate.normalizedHeight_eq_finrank, mul_div_cancel₀ _ positive.ne',
    Height.logHeight_eq_log_mulHeight, Real.exp_log (Height.mulHeight_pos x)]

theorem one_le_exp_scaled_normalizedHeight (x : J → K) :
    1 ≤ Real.exp ((Module.finrank ℚ K : ℝ) * GeomPlaces.normalizedHeight x) := by
  rw [exp_scaled_normalizedHeight]
  exact Height.one_le_mulHeight x

theorem heightInterval_mulHeight (x : J → K) (hx : x ≠ 0)
    (coordinates : List J) (cover : ∀ j, j ∈ coordinates)
    (e : Fin d ≃ (K →+* ℂ)) (sizes : Fin d → J → RatInterval)
    (bounds : ∀ i j, (sizes i j).Encloses ‖e i (x j)‖)
    (finiteFactor : ℚ)
    (finiteEq : (finiteFactor : ℝ) = ∏ᶠ v : FinitePlace K, ⨆ j, v (x j)) :
    (heightInterval coordinates sizes finiteFactor).Encloses (Height.mulHeight x) := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  haveI : Nonempty J := ⟨j⟩
  have nonnegative (i : Fin d) : 0 ≤ ⨆ k, ‖e i (x k)‖ :=
    Finite.le_ciSup_of_le j (norm_nonneg _)
  have arch := RatInterval.listProduct_encloses
    (fun i => RatInterval.listMaximum (sizes i) coordinates)
    (fun i => ⨆ k, ‖e i (x k)‖)
    (fun i => RatInterval.listMaximum_encloses_iSup (sizes i)
      (fun k => ‖e i (x k)‖) (bounds i) (fun _ => norm_nonneg _) coordinates cover)
    nonnegative (List.finRange d)
  rw [← Fin.prod_univ_def] at arch
  have factors :
      (∏ i : Fin d, ⨆ k, ‖e i (x k)‖) =
        ∏ v : InfinitePlace K, (⨆ k, v (x k)) ^ v.mult := by
    calc
      _ = ∏ φ : K →+* ℂ, ⨆ k, ‖φ (x k)‖ := Fintype.prod_equiv e _ _ fun _ => rfl
      _ = _ := prod_over_embeddings (fun v : InfinitePlace K => ⨆ k, v (x k))
  have finiteNonneg : 0 ≤ (finiteFactor : ℝ) := by
    rw [finiteEq]
    exact finprod_nonneg fun v => Finite.le_ciSup_of_le j (v.val.nonneg (x j))
  rw [NumberField.mulHeight_eq hx, ← factors, ← finiteEq]
  exact arch.mul (RatInterval.constant_encloses finiteFactor)
    (Finset.prod_nonneg fun i _ => nonnegative i) finiteNonneg

theorem heightInterval_encloses (x : J → K) (hx : x ≠ 0)
    (coordinates : List J) (cover : ∀ j, j ∈ coordinates)
    (e : Fin d ≃ (K →+* ℂ)) (sizes : Fin d → J → RatInterval)
    (bounds : ∀ i j, (sizes i j).Encloses ‖e i (x j)‖)
    (finiteFactor : ℚ)
    (finiteEq : (finiteFactor : ℝ) = ∏ᶠ v : FinitePlace K, ⨆ j, v (x j)) :
    (heightInterval coordinates sizes finiteFactor).Encloses
      (Real.exp ((Module.finrank ℚ K : ℝ) * GeomPlaces.normalizedHeight x)) := by
  rw [exp_scaled_normalizedHeight]
  exact heightInterval_mulHeight x hx coordinates cover e sizes bounds finiteFactor finiteEq

/-- With an integral representative, the finite input reduces to one
natural number certifying the absolute norm of the coordinate ideal. -/
theorem heightInterval_integral_encloses (x : J → K) (hx : x ≠ 0)
    (y : J → 𝓞 K) (hy : y ≠ 0) (c : K) (hc : c ≠ 0)
    (scale : (fun j => (y j : K)) = c • x)
    (coordinates : List J) (cover : ∀ j, j ∈ coordinates)
    (e : Fin d ≃ (K →+* ℂ)) (sizes : Fin d → J → RatInterval)
    (bounds : ∀ i j, (sizes i j).Encloses ‖e i (y j : K)‖)
    (N : ℕ) (normEq : N = (Ideal.span (Set.range y)).absNorm) :
    (heightInterval coordinates sizes (N : ℚ)⁻¹).Encloses
      (Real.exp ((Module.finrank ℚ K : ℝ) * GeomPlaces.normalizedHeight x)) := by
  have nonzero : (fun j => (y j : K)) ≠ 0 := by
    rw [scale]
    exact smul_ne_zero hc hx
  rw [exp_scaled_normalizedHeight, ← Height.mulHeight_smul_eq_mulHeight x hc, ← scale]
  refine heightInterval_mulHeight _ nonzero coordinates cover e sizes bounds _ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, normEq]
  have eq := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have pos := left_ne_zero_of_mul (eq.trans_ne one_ne_zero)
  apply mul_left_cancel₀ pos
  rw [mul_inv_cancel₀ pos, eq]

end Q476.Algo
