import Mathlib

/-! Executable polynomial tests and evaluation on a finite rational atlas. -/

namespace Q476.Algo

universe u v

/-- Keep products and powers factored when reading the input equations. -/
inductive PolyExpr (σ : Type u) (R : Type v) where
  | const (a : R)
  | var (i : σ)
  | add (p q : PolyExpr σ R)
  | mul (p q : PolyExpr σ R)
  | pow (p : PolyExpr σ R) (n : ℕ)

variable {σ : Type u} {R : Type v} {X : Type*} [CommSemiring R]

namespace PolyExpr

def value (p : PolyExpr σ R) (x : σ → R) : R :=
  match p with
  | .const a => a
  | .var i => x i
  | .add f g => value f x + value g x
  | .mul f g => value f x * value g x
  | .pow f n => value f x ^ n

/-- Mathematical interpretation used in specifications only. -/
noncomputable def toMv : PolyExpr σ R → MvPolynomial σ R
  | .const a => MvPolynomial.C a
  | .var i => MvPolynomial.X i
  | .add f g => toMv f + toMv g
  | .mul f g => toMv f * toMv g
  | .pow f n => toMv f ^ n

theorem value_eq_eval (p : PolyExpr σ R) (x : σ → R) :
    p.value x = MvPolynomial.eval x p.toMv := by
  induction p <;> simp [value, toMv, *]

theorem toMv_surjective : Function.Surjective (toMv (σ := σ) (R := R)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.const a, rfl⟩
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨.add f g, rfl⟩
  | mul_X p i hp =>
    obtain ⟨f, rfl⟩ := hp
    exact ⟨.mul f (.var i), rfl⟩

theorem system_surjective (equations : List (MvPolynomial σ R)) :
    ∃ inputs : List (PolyExpr σ R), inputs.map toMv = equations := by
  induction equations with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨f, rfl⟩ := toMv_surjective p
    obtain ⟨fs, rfl⟩ := ih
    exact ⟨f :: fs, rfl⟩

end PolyExpr

variable [DecidableEq R]

/-- Simultaneous vanishing, including the empty system defining the whole space. -/
def hit (coords : X → σ → R) (equations : List (PolyExpr σ R)) (x : X) : Bool :=
  equations.all (fun p => decide (p.value (coords x) = 0))

theorem hit_iff (coords : X → σ → R) (equations : List (PolyExpr σ R)) (x : X) :
    hit coords equations x = true ↔
      ∀ p ∈ equations, MvPolynomial.eval (coords x) p.toMv = 0 := by
  simp [hit, List.all_eq_true, PolyExpr.value_eq_eval]

theorem hit_iff_of_map (coords : X → σ → R) (inputs : List (PolyExpr σ R))
    (equations : List (MvPolynomial σ R)) (h : inputs.map PolyExpr.toMv = equations)
    (x : X) :
    hit coords inputs x = true ↔ ∀ p ∈ equations, MvPolynomial.eval (coords x) p = 0 := by
  rw [hit_iff, ← h]
  simp

/-- A finite union of zero loci. The empty union is empty. -/
def unionHit (coords : X → σ → R) (systems : List (List (PolyExpr σ R))) (x : X) : Bool :=
  systems.any (fun equations => hit coords equations x)

theorem unionHit_iff (coords : X → σ → R) (systems : List (List (PolyExpr σ R))) (x : X) :
    unionHit coords systems x = true ↔
      ∃ equations ∈ systems, ∀ p ∈ equations, MvPolynomial.eval (coords x) p.toMv = 0 := by
  simp [unionHit, List.any_eq_true, hit_iff]

/-- The target together with the supplied equations of the projected exceptional loci. -/
def exceptionHit (coords : X → σ → R) (target : List (PolyExpr σ R))
    (projected : List (List (PolyExpr σ R))) (x : X) : Bool :=
  hit coords target x || unionHit coords projected x

theorem exceptionHit_iff (coords : X → σ → R) (target : List (PolyExpr σ R))
    (projected : List (List (PolyExpr σ R))) (x : X) :
    exceptionHit coords target projected x = true ↔
      (∀ p ∈ target, MvPolynomial.eval (coords x) p.toMv = 0) ∨
        ∃ equations ∈ projected, ∀ p ∈ equations, MvPolynomial.eval (coords x) p.toMv = 0 := by
  simp only [exceptionHit, Bool.or_eq_true, hit_iff, unionHit_iff]

theorem target_le_exception (coords : X → σ → R) (target : List (PolyExpr σ R))
    (projected : List (List (PolyExpr σ R))) (x : X) :
    hit coords target x = true → exceptionHit coords target projected x = true := by
  intro h
  simp [exceptionHit, h]

variable {d : ℕ}

def chartValue (chart : Fin d → PolyExpr σ R) (z : σ → R) : Fin d → R :=
  fun j => (chart j).value z

theorem chartValue_eq_zero_iff (chart : Fin d → PolyExpr σ R) (z : σ → R) :
    chartValue chart z = 0 ↔ ∀ j, MvPolynomial.eval z (chart j).toMv = 0 := by
  simp [funext_iff, chartValue, PolyExpr.value_eq_eval]

/-- Scan in the given order. Only a nonzero vector may be decoded as a point. -/
def firstChart (charts : List (Fin d → PolyExpr σ R)) (z : σ → R) :
    Option {v : Fin d → R // v ≠ 0} :=
  match charts with
  | [] => none
  | chart :: rest =>
    if h : chartValue chart z = 0 then firstChart rest z
    else some ⟨chartValue chart z, h⟩

theorem firstChart_eq_none_iff (charts : List (Fin d → PolyExpr σ R)) (z : σ → R) :
    firstChart charts z = none ↔ ∀ chart ∈ charts, chartValue chart z = 0 := by
  induction charts with
  | nil => simp [firstChart]
  | cons chart rest ih =>
    by_cases h : chartValue chart z = 0 <;> simp [firstChart, h, ih]

theorem firstChart_some_mem (charts : List (Fin d → PolyExpr σ R)) (z : σ → R)
    (v : {v : Fin d → R // v ≠ 0}) (h : firstChart charts z = some v) :
    ∃ chart ∈ charts, chartValue chart z = v.val := by
  induction charts with
  | nil => simp [firstChart] at h
  | cons chart rest ih =>
    by_cases hz : chartValue chart z = 0
    · rw [firstChart, dif_pos hz] at h
      obtain ⟨c, hc, he⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, he⟩
    · rw [firstChart, dif_neg hz] at h
      exact ⟨chart, List.mem_cons_self, congrArg Subtype.val (Option.some.inj h)⟩

def atlasStep (coords : X → σ → R) (decode : {v : Fin d → R // v ≠ 0} → X)
    (charts : List (Fin d → PolyExpr σ R)) (x : X) : Option X :=
  (firstChart charts (coords x)).map decode

theorem atlasStep_eq_none_iff (coords : X → σ → R) (decode : {v : Fin d → R // v ≠ 0} → X)
    (charts : List (Fin d → PolyExpr σ R)) (x : X) :
    atlasStep coords decode charts x = none ↔
      ∀ chart ∈ charts, ∀ j, MvPolynomial.eval (coords x) (chart j).toMv = 0 := by
  simp [atlasStep, firstChart_eq_none_iff, chartValue_eq_zero_iff]

theorem atlasStep_correct (coords : X → σ → R) (decode : {v : Fin d → R // v ≠ 0} → X)
    (charts : List (Fin d → PolyExpr σ R)) (x y : X)
    (cover : ∃ chart ∈ charts, chartValue chart (coords x) ≠ 0)
    (agree : ∀ chart ∈ charts, ∀ h : chartValue chart (coords x) ≠ 0,
      decode ⟨chartValue chart (coords x), h⟩ = y) :
    atlasStep coords decode charts x = some y := by
  unfold atlasStep
  cases h : firstChart charts (coords x) with
  | none =>
    obtain ⟨chart, hc, hn⟩ := cover
    exact (hn ((firstChart_eq_none_iff charts (coords x)).mp h chart hc)).elim
  | some v =>
    obtain ⟨chart, hc, he⟩ := firstChart_some_mem charts (coords x) v h
    have hn : chartValue chart (coords x) ≠ 0 := he.symm ▸ v.property
    have hv : (⟨chartValue chart (coords x), hn⟩ : {w : Fin d → R // w ≠ 0}) = v :=
      Subtype.ext he
    exact congrArg some ((congrArg decode hv).symm.trans (agree chart hc hn))

end Q476.Algo
