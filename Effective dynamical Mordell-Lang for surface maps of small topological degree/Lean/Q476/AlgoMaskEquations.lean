import Q476.AlgoMasks

/-! Replace the universal quantifier over coefficients by a list of at most
m equations. Each sample either leaves the list unchanged or gives one
elimination step. No linear independence hypothesis is needed. -/

namespace Q476.Algo

variable {K X : Type*} [Field K] {m : ℕ}

namespace MaskElimination

def pairing (v row : Fin m → K) : K := ∑ i, v i * row i

/-- Store each new row before subsequent eliminations evaluate it. -/
def store (v : Fin m → K) : Fin m → K :=
  let entries := Array.ofFn v
  fun i => entries[i.val]'(by simpa only [entries, Array.size_ofFn] using i.isLt)

omit [Field K] in
theorem store_eq (v : Fin m → K) : store v = v := by
  funext i
  simp [store]

def combine (a b : K) (v w : Fin m → K) : Fin m → K :=
  store (fun i => a * v i - b * w i)

theorem pairing_combine (a b : K) (v w row : Fin m → K) :
    pairing (combine a b v w) row = a * pairing v row - b * pairing w row := by
  rw [combine, store_eq]
  simp only [pairing, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem pairing_comm (v w : Fin m → K) : pairing v w = pairing w v := by
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (w i)

def eliminate (row pivot v : Fin m → K) : Fin m → K :=
  combine (pairing pivot row) (pairing v row) v pivot

/-- Moving the elimination to the test row is the induction step for
the universal implication. -/
theorem dual_test (row pivot v test : Fin m → K) :
    pairing v (combine (pairing pivot row) (pairing pivot test) test row) =
      pairing (eliminate row pivot v) test := by
  rw [pairing_comm v, pairing_combine, eliminate, pairing_combine,
    pairing_comm test v, pairing_comm row v, mul_comm (pairing pivot test)]

variable [DecidableEq K]

def update (row : Fin m → K) (vectors : List (Fin m → K)) : List (Fin m → K) :=
  match vectors.find? (fun v => decide (pairing v row ≠ 0)) with
  | none => vectors
  | some pivot => vectors.map (eliminate row pivot)

theorem update_length (row : Fin m → K) (vectors : List (Fin m → K)) :
    (update row vectors).length = vectors.length := by
  unfold update
  split <;> simp

theorem update_vanishes (row : Fin m → K) (vectors : List (Fin m → K)) :
    ∀ v ∈ update row vectors, pairing v row = 0 := by
  unfold update
  cases h : vectors.find? (fun v => decide (pairing v row ≠ 0)) with
  | none => simpa using List.find?_eq_none.mp h
  | some pivot =>
      intro v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      rw [eliminate, pairing_combine, mul_comm (pairing pivot row), sub_self]

theorem update_preserves (row test : Fin m → K) (vectors : List (Fin m → K))
    (old : ∀ v ∈ vectors, pairing v test = 0) :
    ∀ v ∈ update row vectors, pairing v test = 0 := by
  unfold update
  cases h : vectors.find? (fun v => decide (pairing v row ≠ 0)) with
  | none => exact old
  | some pivot =>
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      rw [eliminate, pairing_combine, old w hw, old pivot (List.mem_of_find?_eq_some h)]
      simp

theorem update_complete (row test c : Fin m → K) (vectors : List (Fin m → K))
    (old : ∀ q, (∀ v ∈ vectors, pairing v q = 0) → pairing c q = 0)
    (hc : pairing c row = 0)
    (check : ∀ v ∈ update row vectors, pairing v test = 0) :
    pairing c test = 0 := by
  unfold update at check
  cases h : vectors.find? (fun v => decide (pairing v row ≠ 0)) with
  | none =>
      rw [h] at check
      exact old test check
  | some pivot =>
      rw [h] at check
      have selected := List.find?_some h
      have hp : pairing pivot row ≠ 0 := by simpa using selected
      have transfer := old (combine (pairing pivot row) (pairing pivot test) test row)
        (fun v hv => (dual_test row pivot v test).trans
          (check _ (List.mem_map.mpr ⟨v, hv, rfl⟩)))
      rw [dual_test, eliminate, pairing_combine, hc, zero_mul, sub_zero] at transfer
      exact (mul_eq_zero.mp transfer).resolve_left hp

end MaskElimination

open MaskElimination

variable [DecidableEq K]

def maskEquations (B : Fin m → X → K) : List X → List (Fin m → K)
  | [] => (List.finRange m).map (fun j i => if i = j then 1 else 0)
  | y :: rest => update (store (fun i => B i y)) (maskEquations B rest)

theorem maskEquations_length (B : Fin m → X → K) (T : List X) :
    (maskEquations B T).length = m := by
  induction T with
  | nil => simp [maskEquations]
  | cons y rest ih => rw [maskEquations, update_length, ih]

theorem maskEquations_vanish (B : Fin m → X → K) (T : List X) :
    ∀ c ∈ maskEquations B T, ∀ y ∈ T, ∑ i, c i * B i y = 0 := by
  induction T with
  | nil => simp
  | cons x rest ih =>
      rw [maskEquations, store_eq]
      intro c hc y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact update_vanishes _ _ c hc
      · exact update_preserves _ (fun i => B i y) (maskEquations B rest)
          (fun v hv => ih v hv y h) c hc

theorem maskEquations_complete (B : Fin m → X → K) (T : List X) (test c : Fin m → K)
    (check : ∀ v ∈ maskEquations B T, pairing v test = 0)
    (vanish : ∀ y ∈ T, ∑ i, c i * B i y = 0) : pairing c test = 0 := by
  induction T generalizing test with
  | nil =>
      rw [maskEquations] at check
      have zero (j : Fin m) : test j = 0 := by
        have h := check (fun i => if i = j then 1 else 0)
          (List.mem_map.mpr ⟨j, by simp, rfl⟩)
        simpa [pairing, ite_mul] using h
      simp [pairing, zero]
  | cons y rest ih =>
      rw [maskEquations, store_eq] at check
      exact update_complete (fun i => B i y) test c (maskEquations B rest)
        (fun q hq => ih q hq (fun z hz => vanish z (List.mem_cons_of_mem _ hz)))
        (vanish y List.mem_cons_self) check

theorem maskEquations_iff (B : Fin m → X → K) (T : List X) (x : X) :
    (∀ c ∈ maskEquations B T, ∑ i, c i * B i x = 0) ↔
      ∀ c : Fin m → K, (∀ y ∈ T, ∑ i, c i * B i y = 0) → ∑ i, c i * B i x = 0 := by
  constructor
  · exact fun check c vanish => maskEquations_complete B T (fun i => B i x) c check vanish
  · exact fun all c hc => all c (maskEquations_vanish B T c hc)

/-- A mask representing a component yields a finite simultaneous
vanishing test on the ambient points, with no quantifier over the field. -/
theorem MaskModel.point_maskEquations_iff {C S : Type*} [Fintype S]
    (model : MaskModel X (Fin m → K) C S) (B : Fin m → X → K)
    (support : ∀ c x, x ∈ model.support c ↔ ∑ i, c i * B i x ≠ 0)
    {T : Set S} {part : C} (rep : model.Represents T part)
    (indices : List S) (cover : ∀ s, s ∈ indices ↔ s ∈ T) (x : X) :
    x ∈ model.part part ↔
      ∀ c ∈ maskEquations B (indices.map model.sample), ∑ i, c i * B i x = 0 := by
  rw [model.point_iff rep, maskEquations_iff]
  constructor
  · intro h c zero
    by_contra hx
    apply h
    refine ⟨c, (support c x).mpr hx, ?_⟩
    rintro ⟨s, hs, hit⟩
    exact ((support c (model.sample s)).mp hit)
      (zero _ (List.mem_map.mpr ⟨s, (cover s).mpr hs, rfl⟩))
  · rintro h ⟨c, hx, miss⟩
    apply (support c x).mp hx
    apply h c
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    by_contra hn
    exact miss ⟨s, (cover s).mp hs, (support c (model.sample s)).mpr hn⟩

end Q476.Algo
