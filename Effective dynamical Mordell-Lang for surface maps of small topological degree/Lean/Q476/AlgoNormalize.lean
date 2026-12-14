import Q476.AlgoEquations

/-! Computable projective coordinates and invariance of a finite atlas. -/

namespace Q476.Algo

/-- Store the coordinates with their first nonzero entry equal to one.
Equality is decidable by comparing the finite tuples over a decidable field. -/
abbrev NormalPoint (K : Type*) [Field K] (d : ℕ) :=
  {v : Fin d → K // ∃ i : Fin d, v i = 1 ∧ ∀ j < i, v j = 0}

variable {K : Type*} [Field K] {d : ℕ}

theorem normalPoint_ne_zero (x : NormalPoint K d) : x.val ≠ 0 := by
  obtain ⟨i, hi, _⟩ := x.property
  intro h
  exact zero_ne_one ((congrFun h i).symm.trans hi)

def asProjective (x : NormalPoint K d) : Projectivization K (Fin d → K) :=
  Projectivization.mk K x.val (normalPoint_ne_zero x)

variable [DecidableEq K]

private theorem nonzero_indices (v : {v : Fin d → K // v ≠ 0}) :
    (Finset.univ.filter (fun i => v.val i ≠ 0)).Nonempty := by
  by_contra h
  apply v.property
  funext i
  by_contra hi
  exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

def pivot (v : {v : Fin d → K // v ≠ 0}) : Fin d :=
  (Finset.univ.filter (fun i => v.val i ≠ 0)).min' (nonzero_indices v)

theorem pivot_ne_zero (v : {v : Fin d → K // v ≠ 0}) : v.val (pivot v) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonzero_indices v))).2

theorem pivot_le (v : {v : Fin d → K // v ≠ 0}) (i : Fin d) (hi : v.val i ≠ 0) :
    pivot v ≤ i :=
  Finset.min'_le (Finset.univ.filter (fun j => v.val j ≠ 0)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

def decode (v : {v : Fin d → K // v ≠ 0}) : NormalPoint K d :=
  ⟨fun j => v.val j / v.val (pivot v), by
    refine ⟨pivot v, div_self (pivot_ne_zero v), ?_⟩
    intro j hj
    have hz : v.val j = 0 := by
      by_contra hn
      exact (not_le_of_gt hj) (pivot_le v j hn)
    exact (congrArg (fun t => t / v.val (pivot v)) hz).trans (zero_div _)⟩

theorem decode_normal (x : NormalPoint K d) :
    decode ⟨x.val, normalPoint_ne_zero x⟩ = x := by
  obtain ⟨i, hi, before⟩ := x.property
  have hle := pivot_le ⟨x.val, normalPoint_ne_zero x⟩ i
    (show x.val i ≠ 0 by rw [hi]; exact one_ne_zero)
  have he : pivot ⟨x.val, normalPoint_ne_zero x⟩ = i :=
    hle.eq_or_lt.resolve_right (fun h =>
      pivot_ne_zero ⟨x.val, normalPoint_ne_zero x⟩ (before _ h))
  apply Subtype.ext
  funext j
  change x.val j / x.val (pivot ⟨x.val, normalPoint_ne_zero x⟩) = x.val j
  rw [he, hi, div_one]

theorem decode_scaled (v w : {v : Fin d → K // v ≠ 0}) (a : K) (ha : a ≠ 0)
    (scaled : ∀ i, w.val i = a * v.val i) : decode v = decode w := by
  have he : pivot v = pivot w := by
    apply le_antisymm
    · apply pivot_le
      intro hz
      apply pivot_ne_zero w
      rw [scaled, hz, mul_zero]
    · apply pivot_le
      rw [scaled]
      exact mul_ne_zero ha (pivot_ne_zero v)
  apply Subtype.ext
  funext i
  change v.val i / v.val (pivot v) = w.val i / w.val (pivot w)
  rw [he, scaled i, scaled (pivot w), mul_div_mul_left _ _ ha]

theorem decode_eq_iff (v w : {v : Fin d → K // v ≠ 0}) :
    decode v = decode w ↔ ∃ a : K, a ≠ 0 ∧ ∀ i, w.val i = a * v.val i := by
  constructor
  · intro h
    refine ⟨w.val (pivot w) / v.val (pivot v), div_ne_zero (pivot_ne_zero w)
      (pivot_ne_zero v), ?_⟩
    intro i
    have he : v.val i / v.val (pivot v) = w.val i / w.val (pivot w) :=
      congrFun (congrArg Subtype.val h) i
    calc
      w.val i = w.val i / w.val (pivot w) * w.val (pivot w) :=
        (div_mul_cancel₀ _ (pivot_ne_zero w)).symm
      _ = w.val (pivot w) / v.val (pivot v) * v.val i := by
        rw [← he, div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
  · rintro ⟨a, ha, scaled⟩
    exact decode_scaled v w a ha scaled

/-- The executable equality test represents exactly equality in projective space. -/
theorem decode_eq_projective_iff (v w : {v : Fin d → K // v ≠ 0}) :
    decode v = decode w ↔
      Projectivization.mk K v.val v.property = Projectivization.mk K w.val w.property := by
  rw [decode_eq_iff]
  constructor
  · rintro ⟨a, _, scaled⟩
    symm
    apply (Projectivization.mk_eq_mk_iff' K w.val v.val w.property v.property).mpr
    exact ⟨a, funext (fun i => (scaled i).symm)⟩
  · intro h
    obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff' K w.val v.val w.property v.property).mp h.symm
    have hn : a ≠ 0 := by
      intro hz
      apply w.property
      rw [← ha, hz, zero_smul]
    exact ⟨a, hn, fun i => (congrFun ha i).symm⟩

theorem asProjective_decode (v : {v : Fin d → K // v ≠ 0}) :
    asProjective (decode v) = Projectivization.mk K v.val v.property :=
  (decode_eq_projective_iff ⟨(decode v).val, normalPoint_ne_zero (decode v)⟩ v).mp
    (decode_normal (decode v))

theorem asProjective_bijective :
    Function.Bijective (asProjective (K := K) (d := d)) := by
  constructor
  · intro x y h
    have he := (decode_eq_projective_iff ⟨x.val, normalPoint_ne_zero x⟩
      ⟨y.val, normalPoint_ne_zero y⟩).mpr h
    simpa only [decode_normal] using he
  · intro y
    refine Projectivization.ind ?_ y
    intro v hv
    exact ⟨decode ⟨v, hv⟩, asProjective_decode ⟨v, hv⟩⟩

def projectiveStep (charts : List (Fin d → PolyExpr (Fin d) K)) (x : NormalPoint K d) :
    Option (NormalPoint K d) :=
  atlasStep (fun y : NormalPoint K d => y.val) decode charts x

theorem projectiveStep_cons (chart : Fin d → PolyExpr (Fin d) K)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (x : NormalPoint K d) :
    projectiveStep (chart :: charts) x =
      if h : chartValue chart x.val = 0 then projectiveStep charts x
      else some (decode ⟨chartValue chart x.val, h⟩) := by
  by_cases h : chartValue chart x.val = 0 <;> simp [projectiveStep, atlasStep, firstChart, h]

private theorem projectiveStep_cons_congr (x : NormalPoint K d)
    {p q : Fin d → PolyExpr (Fin d) K} {ps qs : List (Fin d → PolyExpr (Fin d) K)}
    (scaled : ∃ a : K, a ≠ 0 ∧ ∀ i, chartValue q x.val i = a * chartValue p x.val i)
    (rest : projectiveStep ps x = projectiveStep qs x) :
    projectiveStep (p :: ps) x = projectiveStep (q :: qs) x := by
  obtain ⟨a, ha, h⟩ := scaled
  rw [projectiveStep_cons, projectiveStep_cons q]
  by_cases hp : chartValue p x.val = 0
  · have hq : chartValue q x.val = 0 := by
      funext i
      simp only [h i, hp, Pi.zero_apply, mul_zero]
    rw [dif_pos hp, dif_pos hq, rest]
  · have hq : chartValue q x.val ≠ 0 := by
      intro hz
      apply hp
      funext i
      exact (mul_eq_zero.mp ((h i).symm.trans (congrFun hz i))).resolve_left ha
    rw [dif_neg hp, dif_neg hq]
    exact congrArg some (decode_scaled ⟨chartValue p x.val, hp⟩ ⟨chartValue q x.val, hq⟩ a ha h)

/-- Charts may carry different nonzero scalar factors at the evaluated point. -/
theorem projectiveStep_scaled (x : NormalPoint K d)
    (charts other : List (Fin d → PolyExpr (Fin d) K))
    (scaled : List.Forall₂ (fun p q =>
      ∃ a : K, a ≠ 0 ∧ ∀ i, chartValue q x.val i = a * chartValue p x.val i) charts other) :
    projectiveStep charts x = projectiveStep other x := by
  induction scaled with
  | nil => rfl
  | cons h _ ih => exact projectiveStep_cons_congr x h ih

end Q476.Algo
