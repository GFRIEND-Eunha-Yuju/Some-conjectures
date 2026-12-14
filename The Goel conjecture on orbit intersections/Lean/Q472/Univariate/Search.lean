import Q472.Univariate.Bound
import Q472.Univariate.Regroup
import Q472.Univariate.Exceptions
import Q472.Univariate.Period
import Q472.Univariate.Slopes
import Q472.Univariate.Curve
import Q472.Univariate.Schedule

/-! Simultaneous zero sets and the mixed orbit test. The finite search
reads grouped supports, a period and integer bounds. The polynomial
identities and numerical estimates certify these data separately. -/

namespace Q472.Univariate.Search

structure Series (K : Type*) [Field K] where
  ι : Type
  s : Finset ι
  a : ι → Kˣ
  p : ι → Polynomial K

variable {K : Type*} [Field K] [DecidableEq K]

namespace Series

noncomputable def value (x : Series K) (n : ℕ) : K :=
  ∑ i ∈ x.s, (x.p i).eval (n : K) * (x.a i : K) ^ n

noncomputable def support (x : Series K) (b d : ℕ) : Finset Kˣ :=
  Regroup.active x.s x.a x.p b d

noncomputable def poly (x : Series K) (b d : ℕ) : Kˣ → Polynomial K :=
  Regroup.coeff x.s x.a x.p b d

theorem value_zero (x : Series K) (b d : ℕ) (he : x.support b d = ∅)
    (k : ℕ) : x.value (b + d * k) = 0 := by
  rw [value, Regroup.regroup]
  unfold support at he
  rw [he, Finset.sum_empty]

variable [_root_.NumberField K]

structure Estimates (x : Series K) (b d E L C : ℕ) : Prop where
  clears : Period.Clears x.s x.a d
  roots : ∀ u ∈ x.support b d, ∃ (P : Polynomial ℤ) (f : K →+ ℚ),
    (∀ j, f ((x.poly b d u).coeff j) = (P.coeff j : ℚ)) ∧
    P ≠ 0 ∧ P.trailingCoeff.natAbs ≤ E
  slopes : ∃ q : Kˣ → Kˣ → ℚ, Slopes.multiplier (x.support b d) q ≤ L ∧
    ∀ u ∈ x.support b d, ∀ v ∈ x.support b d, ¬ IsOfFinOrder (u / v) →
      0 < q u v ∧ (q u v : ℝ) < Q472.Height.NumberField.height (u / v)
  height : Bound.MinimalHeightBound (x.support b d) (x.poly b d) E C

theorem zero_le {x : Series K} {b d E L C : ℕ} (hd : 0 < d)
    (h : x.Estimates b d E L C) (hs : (x.support b d).Nonempty)
    (k : ℕ) (hz : x.value (b + d * k) = 0) : k ≤ Bound.cutoff E L C := by
  rw [value, Regroup.regroup] at hz
  refine Bound.zero_le hs ?_ ?_ h.height k hz
  · intro u hu v hv hne
    obtain ⟨q, hL, hq⟩ := h.slopes
    have hnt := Period.separated x.s x.a d hd h.clears
      (Regroup.mem_image_of_mem x.s x.a x.p b d hu)
      (Regroup.mem_image_of_mem x.s x.a x.p b d hv) hne
    exact (Slopes.multiplier_spec (x.support b d) q hq u hu v hv hnt).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hL)
        (Q472.Height.NumberField.height_pos_of_not_isOfFinOrder (u / v) hnt).le)
  · intro u hu n hn
    obtain ⟨P, f, hf, hP, hE⟩ := h.roots u hu
    exact (Exceptions.natRoot_le_trailingCoeff (x.poly b d u) P f hf hP hn).trans hE

end Series

variable {J : Type*} [Fintype J]

def full (d : ℕ) (supports : ℕ → J → Finset Kˣ) : Finset ℕ :=
  (Finset.range d).filter (fun b => ∀ j, (supports b j).card = 0)

variable [_root_.NumberField K]

structure Valid (x : J → Series K) (supports : ℕ → J → Finset Kˣ)
    (d E L C : ℕ) : Prop where
  pos : 0 < d
  grouped : ∀ b < d, ∀ j, supports b j = (x j).support b d
  bounds : ∀ b < d, ∀ j, (x j).Estimates b d E L C

variable {x : J → Series K} {supports : ℕ → J → Finset Kˣ} {d E L C : ℕ}

theorem full_zero (h : Valid x supports d E L C) (b : ℕ) (hb : b < d)
    (hm : b ∈ full d supports) (k : ℕ) (j : J) : (x j).value (b + d * k) = 0 := by
  have he := (Finset.mem_filter.mp hm).2 j
  rw [h.grouped b hb j] at he
  exact (x j).value_zero b d (Finset.card_eq_zero.mp he) k

theorem partial_zero_le (h : Valid x supports d E L C) (b : ℕ) (hb : b < d)
    (hm : b ∉ full d supports) (k : ℕ)
    (hz : ∀ j, (x j).value (b + d * k) = 0) : k ≤ Bound.cutoff E L C := by
  by_contra hk
  apply hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, ?_⟩
  intro j
  rw [h.grouped b hb j, Finset.card_eq_zero]
  by_contra hs
  exact hk (Series.zero_le h.pos (h.bounds b hb j) (Finset.nonempty_iff_ne_empty.mpr hs) k (hz j))

/-- A finite list of points and rays for the common zero set. -/
def zeros (supports : ℕ → J → Finset Kˣ) (d E L C : ℕ) (v : ℕ → J → K) :=
  Schedule.zeros d (Bound.cutoff E L C) (full d supports)
    (fun n => decide (∀ j, v n j = 0))

theorem zeros_iff (h : Valid x supports d E L C) (v : ℕ → J → K)
    (hv : ∀ n j, v n j = (x j).value n) (n : ℕ) :
    Schedule.contains (zeros supports d E L C v) n ↔ ∀ j, v n j = 0 := by
  unfold zeros
  have ha : ∀ b < d, b ∈ full d supports → ∀ k : ℕ,
      decide (∀ j, v (b + d * k) j = 0) = true := by
    intro b hb hm k
    apply decide_eq_true
    intro j
    rw [hv, full_zero h b hb hm k j]
  have he : ∀ b < d, b ∉ full d supports → ∀ k : ℕ,
      decide (∀ j, v (b + d * k) j = 0) = true → k ≤ Bound.cutoff E L C := by
    intro b hb hm k hk
    apply partial_zero_le h b hb hm k
    intro j
    rw [← hv]
    exact of_decide_eq_true hk j
  rw [Schedule.zeros_iff (test := fun m => decide (∀ j, v m j = 0)) h.pos ha he n,
    decide_eq_true_eq]

variable {V S : Type*} [DecidableEq V] [Fintype S] [DecidableEq S]

def point (P : ℚ → V) (read : V → ℚ) (f : V → V) (y : V) (m : ℕ) : Bool :=
  decide (P (read (f^[m] y)).num.toNat = f^[m] y)

theorem point_iff (P : ℚ → V) (read : V → ℚ) (f : V → V) (y : V)
    (hr : ∀ t, read (P t) = t) (m : ℕ) :
    point P read f y m = true ↔ ∃ n : ℕ, P n = f^[m] y := by
  rw [point, decide_eq_true_eq]
  exact (Q472.Mixed.Recovery.hit_iff_candidate P read hr _).symm

def solve (supports : ℕ → J → Finset Kˣ) (d E L C : ℕ) (P : ℚ → V)
    (read : V → ℚ) (f : V → V) (y : V) (r : ℕ → Curve.RayData S V) : Bool :=
  Schedule.search d (Bound.cutoff E L C) (full d supports)
    (point P read f y) (fun b => (r b).run f y b d)

/-- The expansion input specifies every scalar value, including nonzero
values. The common zero set follows from the arithmetic estimates. -/
theorem solve_iff (h : Valid x supports d E L C)
    (P : ℚ → V) (read : V → ℚ) (f : V → V) (y : V) (r : ℕ → Curve.RayData S V)
    (hr : ∀ t, read (P t) = t)
    (coord : V → J → K) (hi : Function.Injective coord)
    (hexp : ∀ m j, (x j).value m =
      coord (P (read (f^[m] y))) j - coord (f^[m] y) j)
    (hray : ∀ b < d, b ∈ full d supports →
      (r b).read = read ∧ (r b).Valid f y b d P) :
    solve supports d E L C P read f y r = true ↔ ∃ m n : ℕ, P n = f^[m] y := by
  have hall (b : ℕ) (hb : b < d) (hm : b ∈ full d supports) :
      (r b).run f y b d = true ↔ ∃ k, point P read f y (b + d * k) = true := by
    obtain ⟨he, hv⟩ := hray b hb hm
    have hc (k : ℕ) : P ((r b).read (f^[b + d * k] y)) = f^[b + d * k] y := by
      rw [he]
      apply hi
      funext j
      apply sub_eq_zero.mp
      rw [← hexp, full_zero h b hb hm k j]
    rw [Curve.RayData.run_iff (r b) f y b d P hv hc]
    simp only [point_iff P read f y hr]
  have hbound (b : ℕ) (hb : b < d) (hm : b ∉ full d supports)
      (k : ℕ) (hp : point P read f y (b + d * k) = true) :
      k ≤ Bound.cutoff E L C := by
    have hc := ((Q472.Mixed.Recovery.hit_iff P read hr _).mp
      ((point_iff P read f y hr _).mp hp)).1
    apply partial_zero_le h b hb hm k
    intro j
    rw [hexp, hc, sub_self]
  unfold solve
  rw [Schedule.search_iff (point := point P read f y)
    (ray := fun b => (r b).run f y b d) h.pos hall hbound]
  simp only [point_iff P read f y hr]

end Q472.Univariate.Search
