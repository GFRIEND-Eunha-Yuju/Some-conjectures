import Q472.Univariate.EffectiveLimit
import Q472.Univariate.EffectiveCatalog

/-! A common finite horizon for all coordinates and all residues. -/
namespace Q472.Univariate.EffectiveCutoff

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {r : ℕ}

def terms (data : Fin r → List (Kˣ × List K)) : ℕ :=
  EffectiveCatalog.terms (List.finRange r) data

def values (data : Fin r → List (Kˣ × List K)) (w : ℕ) : List K :=
  EffectiveCatalog.values (List.finRange r) data (Period.degreePeriod w)

def limit (data : Fin r → List (Kˣ × List K)) (w H L : ℕ) : ℕ :=
  EffectiveLimit.limit (values data w) (EffectiveCatalog.degree (List.finRange r) data)
    w H (terms data) L

theorem classify (σ : K →+* ℂ) (data : Fin r → List (Kˣ × List K)) (w H L : ℕ)
    (hw : Module.finrank ℚ K ≤ w) (hh : EffectiveLimit.Projective K (terms data) H)
    (hl : EffectiveLimit.Lower (values data w) L)
    (ok : ℕ → Bool) (hok : ∀ n, ok n = true ↔ ∀ j, EffectiveSeries.eval (data j) n = 0)
    (b : ℕ) (hb : b < Period.degreePeriod w) :
    (∀ k, ok (b + Period.degreePeriod w * k) = true) ∨
      (∀ k, ok (b + Period.degreePeriod w * k) = true → k ≤ limit data w H L) := by
  by_cases ha : ∀ j, (EffectiveSeries.xs (data j)).support b (Period.degreePeriod w) = ∅
  · left
    intro k
    apply (hok _).mpr
    intro j
    rw [← EffectiveSeries.value_eq]
    exact Search.Series.value_zero _ _ _ (ha j) k
  right
  obtain ⟨j,hj⟩ := not_forall.mp ha
  have hs := Finset.nonempty_iff_ne_empty.mpr hj
  have hmem : j ∈ List.finRange r := by simp
  obtain ⟨ht, hbase, hratio, hcoeff, hdeg⟩ :=
    EffectiveCatalog.cover (List.finRange r) data (Period.degreePeriod w) hb hmem
  intro n hn
  have hz := (hok _).mp hn j
  rw [← EffectiveSeries.value_eq, Search.Series.value, Regroup.regroup] at hz
  let x := EffectiveSeries.xs (data j)
  unfold limit
  refine EffectiveLimit.zero_le σ (values data w) _ w H (terms data) L hw hh hl
    (x.support b (Period.degreePeriod w)) (x.poly b (Period.degreePeriod w))
    hs ht hbase hratio hcoeff hdeg ?_ ?_ n hz
  · intro u hu
    exact Regroup.coeff_ne_zero_of_mem x.s x.a x.p b (Period.degreePeriod w) hu
  · intro u hu v hv hne
    exact Period.separated x.s x.a _ (Period.degreePeriod_pos w)
      (Period.clears_degreePeriod x.s x.a w hw)
      (Regroup.mem_image_of_mem x.s x.a x.p b (Period.degreePeriod w) hu)
      (Regroup.mem_image_of_mem x.s x.a x.p b (Period.degreePeriod w) hv) hne

end Q472.Univariate.EffectiveCutoff
