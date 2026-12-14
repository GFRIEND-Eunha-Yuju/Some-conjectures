import Q476.AlgoVector
import Q476.AlgoConstructible
import Q476.AlgoEmbedding

/-! A polynomial vector works if some entry is nonzero and its row of
cross products vanishes. Each disjunct thus needs only d equations. -/

namespace Q476.Algo.VectorCert

variable {σ : Type} {K L : Type*} [Field K] [Field L] {n d : ℕ}

def entry (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (i : Fin d) : PolyExpr σ K :=
  (p i).reindex (Sum.elim (fun a => x a.1 a.2) y)

private theorem entry_value (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (i : Fin d) (z : σ → K) :
    (entry x y p i).value z = value p (fun a j => z (x a j)) (fun j => z (y j)) i := by
  rw [entry, PolyExpr.value_reindex, value]
  apply congrArg (p i).value
  funext a
  cases a <;> rfl

def row (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) (i : Fin d) : Clause σ K :=
  ⟨(List.finRange d).map (fun j =>
    .add (.mul (entry x y p i) (.pow (.var (y j)) (m * (e + 1))))
      (.mul (.const (-1)) (.mul (entry x y p j) (.pow (.var (y i)) (m * (e + 1)))))),
    [entry x y p i]⟩

private theorem row_iff (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) (i : Fin d) (z : σ → K) :
    Clause.Holds (row x y p m e i) z ↔
      (∀ j, value p (fun a k => z (x a k)) (fun k => z (y k)) i * z (y j) ^ (m * (e + 1)) =
        value p (fun a k => z (x a k)) (fun k => z (y k)) j * z (y i) ^ (m * (e + 1))) ∧
      value p (fun a k => z (x a k)) (fun k => z (y k)) i ≠ 0 := by
  simp [Clause.Holds, row, PolyExpr.value, entry_value, ← sub_eq_add_neg, sub_eq_zero]

private theorem pivot_iff (v w : Fin d → K) :
    (∃ i, (∀ j, v i * w j = v j * w i) ∧ v i ≠ 0) ↔
      v ≠ 0 ∧ ∀ i j, v i * w j = v j * w i := by
  constructor
  · rintro ⟨k, cross, hk⟩
    refine ⟨fun h => hk (congrFun h k), ?_⟩
    intro i j
    apply mul_left_cancel₀ hk
    rw [mul_left_comm (v k) (v i), cross j, mul_left_comm (v k) (v j), cross i,
      mul_left_comm (v i) (v j)]
  · rintro ⟨h, cross⟩
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hzero
      exact h (funext hzero)
    exact ⟨i, cross i, hi⟩

def single (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) : DNF σ K :=
  (List.finRange d).map (row x y p m e)

private theorem single_iff (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (p : Form K n d) (m e : ℕ) (z : σ → K) :
    DNF.Holds (single x y p m e) z ↔
      Works p (fun a j => z (x a j)) (fun j => z (y j)) m e := by
  unfold Works
  rw [← pivot_iff (value p (fun a j => z (x a j)) (fun j => z (y j)))
    (fun j => z (y j) ^ (m * (e + 1)))]
  simp [DNF.Holds, single, row_iff]

/-- The blocks may overlap or repeat. No normalization is required. -/
def formula (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (ps : List (Form K n d)) (m e : ℕ) : DNF σ K :=
  ps.flatMap fun p => single x y p m e

theorem formula_iff (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (ps : List (Form K n d)) (m e : ℕ) (z : σ → K) :
    DNF.Holds (formula x y ps m e) z ↔
      ∃ p ∈ ps, Works p (fun i j => z (x i j)) (fun j => z (y j)) m e := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hc
    exact ⟨p, hp, (single_iff x y p m e z).mp ⟨c, hmem, h⟩⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨c, hc, hh⟩ := (single_iff x y p m e z).mpr h
    exact ⟨c, List.mem_flatMap.mpr ⟨p, hp, hc⟩, hh⟩

theorem formula_family_iff [DecidableEq K] (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (ps : List (Form K n d)) (m e : ℕ) (z : σ → K) :
    DNF.Holds (formula x y ps m e) z ↔
      family ps (fun i j => z (x i j)) (fun j => z (y j)) m e = true :=
  (formula_iff x y ps m e z).trans (family_iff _ _ _ _ _).symm

theorem value_map (φ : K →+* L) (p : Form K n d) (x : Fin n → Fin d → K)
    (y : Fin d → K) (j : Fin d) :
    value (mapChart φ p) (fun i k => φ (x i k)) (fun k => φ (y k)) j = φ (value p x y j) := by
  unfold value mapChart
  rw [← PolyExpr.value_mapCoeffs]
  apply congrArg ((p j).mapCoeffs φ).value
  funext a
  cases a <;> rfl

theorem works_map_iff (φ : K →+* L) (p : Form K n d) (x : Fin n → Fin d → K)
    (y : Fin d → K) (m e : ℕ) :
    Works (mapChart φ p) (fun i j => φ (x i j)) (fun j => φ (y j)) m e ↔
      Works p x y m e := by
  unfold Works
  constructor
  · rintro ⟨hn, cross⟩
    constructor
    · intro h
      apply hn
      funext j
      rw [value_map, h, Pi.zero_apply, map_zero, Pi.zero_apply]
    · intro i j
      apply φ.injective
      simpa only [map_mul, map_pow, value_map] using cross i j
  · rintro ⟨hn, cross⟩
    constructor
    · intro h
      apply hn
      funext j
      apply φ.injective
      rw [← value_map, h, Pi.zero_apply, Pi.zero_apply, map_zero]
    · intro i j
      simpa only [map_mul, map_pow, value_map] using congrArg φ (cross i j)

theorem formula_map_iff (φ : K →+* L) (x : Fin n → Fin d → σ) (y : Fin d → σ)
    (ps : List (Form K n d)) (m e : ℕ) (z : σ → K) :
    DNF.Holds (formula x y (ps.map (mapChart φ)) m e) (φ ∘ z) ↔
      ∃ p ∈ ps, Works p (fun i j => z (x i j)) (fun j => z (y j)) m e := by
  rw [formula_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, hp, (works_map_iff φ p (fun i j => z (x i j)) (fun j => z (y j)) m e).mp h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨mapChart φ p, List.mem_map.mpr ⟨p, hp, rfl⟩,
      (works_map_iff φ p (fun i j => z (x i j)) (fun j => z (y j)) m e).mpr h⟩

end Q476.Algo.VectorCert
