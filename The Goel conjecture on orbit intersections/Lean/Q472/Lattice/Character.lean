import Q472.Lattice.Cells
import Q472.Lattice.Periodic

/-!
Compile group-valued equations to a finite disjunction of integer systems.
On the zero set of the free coordinates, the group equations depend only on
the two residues modulo the common multiplier. In each nonempty cell the
integer line at parameter zero supplies a representative for checking torsion.
-/

namespace Q472.Lattice.Character

variable {G : Type*} [AddCommGroup G] {s : ℕ} {f : (Fin s → ℤ) →+ G}

private theorem nontrivial (F : Free f) (rows : List (Row s))
    (h : ∃ w ∈ rows, ∀ n : ℕ, 0 < n → n • f w.a ≠ 0)
    (cs : List Constraint) (hc : cs ∈ cells F.D (equations F rows)) :
    ∃ w ∈ cs, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0) := by
  obtain ⟨w, hw, ht⟩ := equations_nontrivial F rows h
  exact ⟨w, cells_subset _ _ _ hc w hw, ht⟩

private theorem same_value (F : Free f) (rows : List (Row s))
    (cs : List Constraint) (hc : cs ∈ cells F.D (equations F rows))
    (x y u v : ℤ) (hxy : ∀ w ∈ cs, w.Holds x y) (huv : ∀ w ∈ cs, w.Holds u v)
    (w : Row s) (hw : w ∈ rows) : f (w.eval x y) = f (w.eval u v) := by
  obtain ⟨hx, hy⟩ := cells_congr _ _ _ hc x y u v hxy huv
  exact periodic F w x y u v hx hy
    ((equations_iff F rows x y).mp (fun a ha => hxy a (cells_subset _ _ _ hc a ha)) w hw)
    ((equations_iff F rows u v).mp (fun a ha => huv a (cells_subset _ _ _ hc a ha)) w hw)

variable [DecidableEq G]

def keep (f : (Fin s → ℤ) →+ G) (rows : List (Row s)) (cs : List Constraint) : Bool :=
  match solve cs with
  | none => false
  | some l => rows.all fun w => decide (f (w.eval (l.x 0) (l.y 0)) = 0)

def systems (F : Free f) (rows : List (Row s)) : List (List Constraint) :=
  (cells F.D (equations F rows)).filter (keep f rows)

theorem systems_nontrivial (F : Free f) (rows : List (Row s))
    (h : ∃ w ∈ rows, ∀ n : ℕ, 0 < n → n • f w.a ≠ 0) :
    ∀ cs ∈ systems F rows, ∃ w ∈ cs, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0) := by
  intro cs hc
  exact nontrivial F rows h cs (List.mem_filter.mp hc).1

private theorem keep_iff (F : Free f) (rows : List (Row s))
    (h : ∃ w ∈ rows, ∀ n : ℕ, 0 < n → n • f w.a ≠ 0)
    (cs : List Constraint) (hc : cs ∈ cells F.D (equations F rows))
    (x y : ℤ) (hxy : ∀ w ∈ cs, w.Holds x y) :
    keep f rows cs = true ↔ ∀ w ∈ rows, f (w.eval x y) = 0 := by
  have hn := nontrivial F rows h cs hc
  obtain ⟨l, he, _⟩ := (solve_iff cs x y hn).mpr hxy
  have hl := (solve_iff cs (l.x 0) (l.y 0) hn).mp ⟨l, he, 0, rfl, rfl⟩
  simp only [keep, he, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hh w hw
    rw [same_value F rows cs hc x y (l.x 0) (l.y 0) hxy hl w hw]
    exact hh w hw
  · intro hh w hw
    rw [← same_value F rows cs hc x y (l.x 0) (l.y 0) hxy hl w hw]
    exact hh w hw

theorem systems_iff (F : Free f) (rows : List (Row s))
    (h : ∃ w ∈ rows, ∀ n : ℕ, 0 < n → n • f w.a ≠ 0) (x y : ℤ) :
    (∃ cs ∈ systems F rows, ∀ w ∈ cs, w.Holds x y) ↔
      ∀ w ∈ rows, f (w.eval x y) = 0 := by
  constructor
  · rintro ⟨cs, hc, hxy⟩
    obtain ⟨hmem, hk⟩ := List.mem_filter.mp hc
    exact (keep_iff F rows h cs hmem x y hxy).mp hk
  · intro hh
    have he : ∀ w ∈ equations F rows, w.Holds x y := by
      apply (equations_iff F rows x y).mpr
      intro w hw
      apply (F.spec _).mpr
      rw [hh w hw, smul_zero]
    obtain ⟨cs, hc, hxy⟩ := cells_cover F.D F.pos _ x y he
    exact ⟨cs, List.mem_filter.mpr ⟨hc, (keep_iff F rows h cs hc x y hxy).mpr hh⟩, hxy⟩

end Q472.Lattice.Character
