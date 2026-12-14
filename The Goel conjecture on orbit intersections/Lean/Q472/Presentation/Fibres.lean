import Q472.Presentation.Presentation

/-!
# Q472, §5. Fibre tests from lists of rational preimages

The geometric input enumerates the rational preimages of multiplication
by each integer at least two. Lists may contain duplicates. Both tests
return false outside this range without calling the enumerator.
-/

namespace Q472.Presentation.Fibres

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Test the fibre of zero pointwise and the other fibres for nonemptiness. -/
def ofRoots (roots : ℕ → G → List G)
    (spec : ∀ q : ℕ, 2 ≤ q → ∀ x y : G, y ∈ roots q x ↔ (q : ℤ) • y = x) :
    FibreTests G where
  noTorsion q :=
    if 2 ≤ q then (roots q 0).all (fun y => decide (y = 0)) else false
  divisible q x :=
    if 2 ≤ q then (roots q x).any (fun _ => true) else false
  free_spec := by
    intro q hq
    simp only [if_pos hq, List.all_eq_true, decide_eq_true_eq, spec q hq]
  div_spec := by
    intro q hq x
    simp only [if_pos hq, List.any_eq_true, spec q hq, eq_self_iff_true, and_true]

/-- The same procedure for preimages specified by natural scalar multiplication. -/
def ofNsmulRoots (roots : ℕ → G → List G)
    (spec : ∀ q : ℕ, 2 ≤ q → ∀ x y : G, y ∈ roots q x ↔ q • y = x) :
    FibreTests G :=
  ofRoots roots (by
    intro q hq x y
    simpa only [natCast_zsmul] using spec q hq x y)

end Q472.Presentation.Fibres
