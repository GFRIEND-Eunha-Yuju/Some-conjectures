import Q472.Abelian.FormulaInputModel

/-!
Represent a rational point by the unique vector whose first nonzero
coordinate is one. The abstract group elements in this file are used
in proofs, never to evaluate a formula.
-/
namespace Q472.Abelian.FormulaInput
variable {K G : Type*} [Field K] [AddCommGroup G] {d s : ℕ} {P : Input K d s}

structure Point {K : Type*} [Field K] {d s : ℕ} (P : Input K d s) where
  val : Fin d → K
  nz : ∃ i, val i ≠ 0
  vanishes : ∀ j, (P.equations j).eval val = 0
  first : ∀ i, val i ≠ 0 → (∀ j, j < i → val j = 0) → val i = 1
  deriving DecidableEq

theorem Point.ext {u v : Point P} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

variable [DecidableEq K]

def indices (w : Fin d → K) : Finset (Fin d) :=
  Finset.univ.filter fun i => w i ≠ 0

theorem indices_nonempty (w : Fin d → K) (h : ∃ i, w i ≠ 0) : (indices w).Nonempty := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

def pivot (w : Fin d → K) (h : ∃ i, w i ≠ 0) : Fin d :=
  (indices w).min' (indices_nonempty w h)

theorem pivot_ne (w : Fin d → K) (h : ∃ i, w i ≠ 0) : w (pivot w h) ≠ 0 :=
  (Finset.mem_filter.mp ((indices w).min'_mem (indices_nonempty w h))).2

theorem pivot_le (w : Fin d → K) (h : ∃ i, w i ≠ 0) (j : Fin d) (hj : w j ≠ 0) :
    pivot w h ≤ j := by
  have hmem : j ∈ indices w := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact Finset.min'_le (indices w) j hmem

theorem before_pivot (w : Fin d → K) (h : ∃ i, w i ≠ 0) (j : Fin d)
    (hj : j < pivot w h) : w j = 0 := by
  by_contra hn
  exact (not_le_of_gt hj) (pivot_le w h j hn)

variable (M : Meaning P K G)

theorem Point.unique {u v : Point P} {x : G} (hu : M.rep u.val x) (hv : M.rep v.val x) :
    u = v := by
  obtain ⟨c, hc, he⟩ := (M.projective hu hv).mp rfl
  let i := pivot u.val u.nz
  have hne : u.val i ≠ 0 := pivot_ne _ _
  have h1 : u.val i = 1 := u.first i hne (before_pivot _ _)
  have h2 : v.val i = 1 := by
    apply v.first
    · intro h
      exact hne ((he i).trans (by rw [h, mul_zero]))
    · intro j hj
      have hz := before_pivot u.val u.nz j hj
      rw [he] at hz
      exact (mul_eq_zero.mp hz).resolve_left hc
  have hc1 : c = 1 := by simpa only [h1, h2, mul_one] using (he i).symm
  apply Point.ext
  funext j
  simpa only [hc1, one_mul] using he j

omit [DecidableEq K] in
theorem Point.rep_exists (x : Point P) : ∃ g, M.rep x.val g :=
  (M.equations x.val x.nz).mp x.vanishes

def normalizedVector (w : Fin d → K) (h : ∃ i, w i ≠ 0) : Fin d → K :=
  fun j => (w (pivot w h))⁻¹ * w j

theorem normalized_pivot (w : Fin d → K) (h : ∃ i, w i ≠ 0) :
    normalizedVector w h (pivot w h) = 1 :=
  inv_mul_cancel₀ (pivot_ne w h)

theorem normalized_first (w : Fin d → K) (h : ∃ i, w i ≠ 0) :
    ∀ i, normalizedVector w h i ≠ 0 →
      (∀ j, j < i → normalizedVector w h j = 0) → normalizedVector w h i = 1 := by
  intro i hn hfirst
  have hi : pivot w h ≤ i := pivot_le w h i (by
    intro z
    exact hn (by simp [normalizedVector, z]))
  rcases hi.eq_or_lt with e | hlt
  · rw [← e]
    exact normalized_pivot w h
  · exact (one_ne_zero ((normalized_pivot w h).symm.trans (hfirst _ hlt))).elim

def normalize (w : Fin d → K) (h : ∃ x, M.rep w x) : Point P :=
  let hn := h.elim fun _ hx => M.nonzero hx
  { val := normalizedVector w hn
    nz := ⟨pivot w hn, by rw [normalized_pivot]; exact one_ne_zero⟩
    vanishes := by
      apply (M.equations _ ⟨pivot w hn, by rw [normalized_pivot]; exact one_ne_zero⟩).mpr
      obtain ⟨x, hx⟩ := h
      exact ⟨x, M.scale hx _ (inv_ne_zero (pivot_ne w hn))⟩
    first := normalized_first w hn }

def read (w : Fin d → K) : Point P :=
  if h : (∃ i, w i ≠ 0) ∧ ∀ j, (P.equations j).eval w = 0 then
    normalize M w ((M.equations w h.1).mp h.2)
  else normalize M P.origin ⟨0, M.origin⟩

theorem read_rep {w : Fin d → K} {x : G} (hw : M.rep w x) : M.rep (read M w).val x := by
  have hn := M.nonzero hw
  have he := (M.equations w hn).mpr ⟨x, hw⟩
  rw [read, dite_eq_left (And.intro hn he)]
  exact M.scale hw _ (inv_ne_zero (pivot_ne w hn))

/-- The semantic decoding is solely for the correctness proof. -/
noncomputable def decode (x : Point P) : G :=
  Classical.choose (Point.rep_exists M x)

theorem decode_rep (x : Point P) : M.rep x.val (decode M x) :=
  Classical.choose_spec (Point.rep_exists M x)

theorem decode_read {w : Fin d → K} {x : G} (hw : M.rep w x) :
    decode M (read M w) = x :=
  M.unique (decode_rep M _) (read_rep M hw)

theorem decode_injective : Function.Injective (decode M) := by
  intro x y h
  apply Point.unique M (decode_rep M x)
  rw [h]
  exact decode_rep M y

theorem decode_surjective : Function.Surjective (decode M) := by
  intro x
  obtain ⟨w, hw⟩ := M.cover x
  exact ⟨read M w, decode_read M hw⟩

def origin : Point P := read M P.origin

def subtract (x y : Point P) : Point P :=
  read M (selectPiece (Sum.elim x.val y.val) P.subtraction)

theorem decode_zero : decode M (origin M) = 0 :=
  decode_read M M.origin

theorem decode_sub (x y : Point P) :
    decode M (subtract M x y) = decode M x - decode M y :=
  decode_read M (selectPiece_spec (M.subtraction (decode_rep M x) (decode_rep M y)))

end Q472.Abelian.FormulaInput
