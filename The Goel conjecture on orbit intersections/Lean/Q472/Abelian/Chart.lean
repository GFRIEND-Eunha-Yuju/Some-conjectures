import Q472.Presentation.Fibres

/-!
Finite affine charts for rational division fibres.  The root routine only
needs to handle nonzero univariate polynomials.  Overlaps and repeated roots
are harmless.  A chart may also contain auxiliary variables for open sets.
-/

namespace Q472.Presentation.Chart

open Polynomial

variable {K G : Type*}

/-- Enumerate the product without choosing an order on the field. -/
def tuples : {n : ℕ} → (Fin n → List K) → List (Fin n → K)
  | 0, _ => [Fin.elim0]
  | n + 1, l =>
    let tail := tuples (n := n) (fun i => l i.succ)
    (l 0).flatMap fun a => tail.map fun v => Fin.cons a v

theorem mem_tuples {n : ℕ} (l : Fin n → List K) (v : Fin n → K) :
    v ∈ tuples l ↔ ∀ i, v i ∈ l i := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      rw [tuples, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    rw [tuples]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, w, hw, rfl⟩ i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ha
      | succ j => simpa only [Fin.cons_succ] using (ih _ w).mp hw j
    · intro h
      refine ⟨v 0, h 0, fun i => v i.succ, (ih _ _).mpr (fun i => h i.succ), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp

variable [Field K]

structure Piece (K G : Type*) [Field K] where
  n : ℕ
  test : (Fin n → K) → Bool
  polynomial : Fin n → Polynomial K
  nonzero : ∀ i, polynomial i ≠ 0
  eliminates : ∀ v, test v = true → ∀ i, (polynomial i).eval (v i) = 0
  readPoint : (Fin n → K) → G

variable (roots : Polynomial K → List K)
  (roots_spec : ∀ p : Polynomial K, p ≠ 0 → ∀ a : K, a ∈ roots p ↔ p.eval a = 0)

def solutions (c : Piece K G) : List (Fin c.n → K) :=
  (tuples fun i => roots (c.polynomial i)).filter c.test

include roots_spec in
theorem mem_solutions (c : Piece K G) (v : Fin c.n → K) :
    v ∈ solutions roots c ↔ c.test v = true := by
  rw [solutions, List.mem_filter, mem_tuples]
  exact ⟨And.right, fun hv => ⟨fun i =>
    (roots_spec _ (c.nonzero i) _).mpr (c.eliminates v hv i), hv⟩⟩

def points (charts : List (Piece K G)) : List G :=
  charts.flatMap fun c => (solutions roots c).map c.readPoint

include roots_spec in
theorem mem_points (charts : List (Piece K G)) (y : G) :
    y ∈ points roots charts ↔
      ∃ c ∈ charts, ∃ v, c.test v = true ∧ c.readPoint v = y := by
  simp only [points, List.mem_flatMap, List.mem_map, mem_solutions roots roots_spec]

section Fibres

variable [AddCommGroup G] [DecidableEq G]

/-- Only the geometric chart builder and the univariate solver are external.
The builder is never called for q below two. -/
def fibreTests
    (charts : ∀ q : ℕ, 2 ≤ q → G → List (Piece K G))
    (cover : ∀ q : ℕ, ∀ hq : 2 ≤ q, ∀ x y : G,
      (∃ c ∈ charts q hq x, ∃ v, c.test v = true ∧ c.readPoint v = y) ↔ q • y = x)
    (correct : ∀ p : Polynomial K, p ≠ 0 → ∀ a : K, a ∈ roots p ↔ p.eval a = 0) :
    FibreTests G :=
  Fibres.ofNsmulRoots
    (fun q x => if hq : 2 ≤ q then points roots (charts q hq x) else [])
    (by
      intro q hq x y
      rw [dite_eq_left hq, mem_points roots correct, cover q hq])

end Fibres

section Elimination

variable {R : Type*} [CommRing R] [Algebra K R] {m n : ℕ}

/-- Effective operations on univariate polynomial codes.  R may be an
effective representation of the ambient polynomial algebra. -/
structure Codes (K R : Type*) [Field K] [CommRing R] [Algebra K R] where
  polynomial : ℕ → Polynomial K
  nonzero : ∀ i, polynomial i ≠ 0
  complete : ∀ p : Polynomial K, p ≠ 0 → ∃ i, polynomial i = p
  substitute : ℕ → R → R
  substitute_spec : ∀ i z, substitute i z = Polynomial.aeval z (polynomial i)

/-- Integrality of each coordinate in a finite algebra yields a finite
certificate in the original ring, even for a nonreduced or empty chart. -/
theorem exists_relation (F : Fin m → R)
    (finite : Module.Finite K (R ⧸ Ideal.span (Set.range F))) (z : R) :
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ a : Fin m → R, (∑ j, a j * F j) = Polynomial.aeval z p := by
  let I := Ideal.span (Set.range F)
  let π := Ideal.Quotient.mkₐ K I
  let _ : Module.Finite K (R ⧸ I) := finite
  obtain ⟨p, hp, hz⟩ := IsIntegral.of_finite K (π z)
  have h : Polynomial.aeval z p ∈ Ideal.span (Set.range F) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (Polynomial.aeval z p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hz
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  exact ⟨p, hp.ne_zero, a, ha⟩

variable [Encodable R] [DecidableEq R]

def trial (R : Type*) [CommRing R] [Encodable R] (m k : ℕ) : ℕ × (Fin m → R) :=
  (Encodable.decode (α := ℕ × (Fin m → R)) k).getD (0, fun _ => 0)

variable (codes : Codes K R) (F : Fin m → R)

def check (z : R) (k : ℕ) : Bool :=
  let c := trial R m k
  decide ((∑ j, c.2 j * F j) = codes.substitute c.1 z)

theorem check_iff (z : R) (k : ℕ) :
    check codes F z k = true ↔
      (∑ j, (trial R m k).2 j * F j) =
        Polynomial.aeval z (codes.polynomial (trial R m k).1) := by
  simp only [check, decide_eq_true_eq, codes.substitute_spec]

variable (finite : Module.Finite K (R ⧸ Ideal.span (Set.range F)))

include finite in
theorem succeeds (z : R) : ∃ k, check codes F z k = true := by
  obtain ⟨p, hp, a, ha⟩ := exists_relation F finite z
  obtain ⟨i, hi⟩ := codes.complete p hp
  refine ⟨Encodable.encode (i, a), (check_iff codes F z _).mpr ?_⟩
  have ht : trial R m (Encodable.encode (i, a)) = (i, a) := by
    simp [trial, Encodable.encodek]
  rw [ht]
  change (∑ j, a j * F j) = Polynomial.aeval z (codes.polynomial i)
  rw [hi]
  exact ha

/-- Search separately for each coordinate. The proof of finiteness is
erased. The search only computes finite sums and tests equality in R. -/
def eliminant (z : R) : Polynomial K :=
  codes.polynomial (trial R m (Nat.find (succeeds codes F finite z))).1

theorem eliminant_ne (z : R) : eliminant codes F finite z ≠ 0 :=
  codes.nonzero _

theorem vanishes (z : R) (e : R →ₐ[K] K) (h : ∀ j, e (F j) = 0) :
    (eliminant codes F finite z).eval (e z) = 0 := by
  have he := (check_iff codes F z _).mp (Nat.find_spec (succeeds codes F finite z))
  rw [← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, eliminant, ← he]
  simp only [map_sum, map_mul, h, mul_zero, Finset.sum_const_zero]

variable [DecidableEq K]

/-- Construct the chart from its equations, coordinate functions and
evaluation maps. Finiteness of the quotient is used only for termination. -/
def ofFinite (coord : Fin n → R) (ev : (Fin n → K) → R →ₐ[K] K)
    (on_coord : ∀ v i, ev v (coord i) = v i) (readPoint : (Fin n → K) → G) :
    Piece K G where
  n := n
  test v := decide (∀ j, ev v (F j) = 0)
  polynomial i := eliminant codes F finite (coord i)
  nonzero i := eliminant_ne codes F finite (coord i)
  eliminates := by
    intro v hv i
    have h : ∀ j, ev v (F j) = 0 := of_decide_eq_true hv
    simpa only [on_coord] using vanishes codes F finite (coord i) (ev v) h
  readPoint := readPoint

theorem mem_ofFinite
    (correct : ∀ p : Polynomial K, p ≠ 0 → ∀ a : K, a ∈ roots p ↔ p.eval a = 0)
    (coord : Fin n → R) (ev : (Fin n → K) → R →ₐ[K] K)
    (on_coord : ∀ v i, ev v (coord i) = v i) (readPoint : (Fin n → K) → G)
    (v : Fin n → K) :
    v ∈ solutions roots (ofFinite codes F finite coord ev on_coord readPoint) ↔
      ∀ j, ev v (F j) = 0 := by
  refine (mem_solutions roots correct (ofFinite codes F finite coord ev on_coord readPoint) v).trans ?_
  change decide (∀ j, ev v (F j) = 0) = true ↔ ∀ j, ev v (F j) = 0
  rw [decide_eq_true_eq]

end Elimination

end Q472.Presentation.Chart
