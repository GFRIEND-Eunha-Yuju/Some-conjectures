import Q472.Univariate.Concrete

/-!
On each residue, evaluate the curve identity at one index beyond the
common cutoff. A zero there forces the whole residue to vanish. Neither
the grouped support nor the splitting field occurs in the program.
-/
namespace Q472.Univariate.Probe

open RightOrbit

variable {r : ℕ}

def whole (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (d limit : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun b =>
    let z := Integral.vectorQ (values A y (b + d * (limit + 1)))
    left (Residual.read w z) = z

def run (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (d limit : ℕ) : Bool :=
  letI : NeZero (Clear.denominator w) := ⟨(Clear.denominator_pos w).ne'⟩
  Schedule.search d limit (whole A y left w d limit)
    (Search.point left (Residual.read w) (Integral.matrixQ A).mulVec (Integral.vectorQ y))
    (fun b => (data A y w d b).run (Integral.matrixQ A).mulVec (Integral.vectorQ y) b d)

variable {K : Type*} [Field K] [DecidableEq K] [_root_.NumberField K]

omit [DecidableEq K] [_root_.NumberField K] in
private theorem full_mem_range {J : Type*} [Fintype J]
    {d b : ℕ} {supports : ℕ → J → Finset Kˣ}
    (hb : b ∈ Search.full d supports) : b ∈ Finset.range d :=
  (Finset.mem_filter.mp hb).1

theorem whole_eq (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ)
    (h : Concrete.Certificate A y P w supports d E L C)
    (left : ℚ → Fin r → ℚ) (hleft : ∀ t, left t = Residual.eval P t) :
    whole A y left w d (Bound.cutoff E L C) = Search.full d supports := by
  obtain ⟨x, hv, hx⟩ := h.series
  ext b
  constructor
  · intro hb
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
    have hbd := Finset.mem_range.mp hb
    by_contra hn
    have hl := Search.partial_zero_le hv b hbd hn (Bound.cutoff E L C + 1)
    apply Nat.not_succ_le_self (Bound.cutoff E L C)
    apply hl
    intro j
    rw [hx, ← hleft]
    exact sub_eq_zero.mpr (congrArg (fun z : Fin r → ℚ => (z j : K)) he)
  · intro hb
    have hr := full_mem_range hb
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    apply Residual.coord_injective K
    funext j
    have hz := Search.full_zero hv b (Finset.mem_range.mp hr) hb (Bound.cutoff E L C + 1) j
    rw [hx, ← hleft] at hz
    exact sub_eq_zero.mp hz

theorem run_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ)
    (h : Concrete.Certificate A y P w supports d E L C)
    (left : ℚ → Fin r → ℚ) (hleft : ∀ t, left t = Residual.eval P t) :
    run A y left w d (Bound.cutoff E L C) = true ↔
      ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y) := by
  rw [← Concrete.run_iff A y P w supports d E L C h left hleft]
  unfold run
  rw [whole_eq A y P w supports d E L C h left hleft]
  rfl

end Q472.Univariate.Probe
