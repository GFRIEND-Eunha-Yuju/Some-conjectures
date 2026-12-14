import Q472.Geometry.Affine
import Q472.Geometry.Periodic
import Q472.Geometry.Torsion

/-!
Section 5, final reduction. Each original action is supplied with its induced
maps on free coordinates and on the finite quotient. A schedule records the
bounded preperiod and period certificate. The reduction works for any such
certificates on the two sides, even for unrelated actions.
-/

namespace Q472.Geometry.Reduction

variable {G S : Type*} [AddCommGroup G] {r : ℕ}
variable {π : G →+ (Fin r → ℤ)} {q : G → S}

/-- An orbit with compatible free and finite coordinates. -/
structure Orbit (π : G →+ (Fin r → ℤ)) (q : G → S) where
  initial : G
  advance : G → G
  linear : (Fin r → ℤ) →+ (Fin r → ℤ)
  translation : Fin r → ℤ
  transition : S → S
  free_step : ∀ x, π (advance x) = Affine.step linear translation (π x)
  finite_step : ∀ x, q (advance x) = transition (q x)

theorem project_iterate {X Y : Type*} (f : X → X) (g : Y → Y) (p : X → Y)
    (h : ∀ x, p (f x) = g (p x)) (x : X) (n : ℕ) :
    p (f^[n] x) = g^[n] (p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

variable [Fintype S]

/-- The first `cut` offsets have step zero. The others have step `size - cut`. -/
structure Schedule (a : Orbit π q) where
  cut : ℕ
  size : ℕ
  earlier : cut < size
  bound : size ≤ Fintype.card S
  covers : ∀ n : ℕ, ∃ i : Fin size, ∃ k : ℕ,
    n = i.val + Periodic.step cut size i.val * k
  fixed : ∀ i : Fin size, ∀ k : ℕ,
    a.transition^[i.val + Periodic.step cut size i.val * k] (q a.initial) =
      a.transition^[i.val] (q a.initial)

theorem schedule_exists (a : Orbit π q) : Nonempty (Schedule a) := by
  obtain ⟨i, j, hij, hj, hc, hf⟩ := Periodic.exists_branches a.transition (q a.initial)
  exact ⟨⟨i, j, hij, hj, hc, hf⟩⟩

/-- Select an actual schedule by bounded search on the supplied finite type. -/
def schedule [DecidableEq S] (a : Orbit π q) : Schedule a :=
  let p := Periodic.firstRepeat a.transition (q a.initial)
  ⟨p.val.1, p.val.2, p.property.1, p.property.2.1,
    Periodic.cover p.property.1,
    Periodic.constant_on_branch p.property.1 p.property.2.2⟩

variable {a b : Orbit π q}

theorem pair_bound (s : Schedule a) (t : Schedule b) :
    s.size * t.size ≤ Fintype.card S ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul s.bound t.bound

def index (s : Schedule a) (i : Fin s.size) (k : ℕ) : ℕ :=
  i.val + Periodic.step s.cut s.size i.val * k

def label (s : Schedule a) (i : Fin s.size) : S :=
  a.transition^[i.val] (q a.initial)

/-- An additive orbit on a common lattice, starting at the shifted point. -/
def lifted (s : Schedule a) (i : Fin s.size) (k : ℕ) : (Fin r → ℤ) × ℤ :=
  (Affine.branch a.linear a.translation (Periodic.step s.cut s.size i.val))^[k]
    ((Affine.step a.linear a.translation)^[i.val] (π a.initial), 1)

theorem lifted_eq (s : Schedule a) (i : Fin s.size) (k : ℕ) :
    lifted s i k = (π (a.advance^[index s i k] a.initial), 1) := by
  unfold lifted index
  rw [Affine.iterate_branch,
    project_iterate a.advance (Affine.step a.linear a.translation) π a.free_step]

theorem quotient_eq (s : Schedule a) (i : Fin s.size) (k : ℕ) :
    q (a.advance^[index s i k] a.initial) = label s i := by
  rw [project_iterate a.advance a.transition q a.finite_step]
  exact s.fixed i k

variable {e : ℕ}

/-- At each pair of parameters the congruence check is independent of both. -/
theorem point_eq_iff (he : 0 < e) (hker : ∀ z : G, π z = 0 → e • z = 0)
    (hmod : ∀ x y : G, q x = q y ↔ ∃ z : G, x - y = e • z)
    (s : Schedule a) (t : Schedule b) (i : Fin s.size) (j : Fin t.size) (k l : ℕ) :
    a.advance^[index s i k] a.initial = b.advance^[index t j l] b.initial ↔
      label s i = label t j ∧ lifted s i k = lifted t j l := by
  rw [Torsion.eq_iff_free_nsmul π e hker (Torsion.lattice_nsmul_injective r he),
    ← hmod, quotient_eq s i k, quotient_eq t j l, lifted_eq s i k, lifted_eq t j l]
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨hq, congrArg (fun z : Fin r → ℤ => (z, (1 : ℤ))) h⟩
  · rintro ⟨hq, h⟩
    exact ⟨congrArg Prod.fst h, hq⟩

/-- At most `(Fintype.card S)^2` comparisons of additive orbits suffice. -/
theorem hit_iff (he : 0 < e) (hker : ∀ z : G, π z = 0 → e • z = 0)
    (hmod : ∀ x y : G, q x = q y ↔ ∃ z : G, x - y = e • z)
    (s : Schedule a) (t : Schedule b) :
    (∃ n m : ℕ, a.advance^[n] a.initial = b.advance^[m] b.initial) ↔
      ∃ i : Fin s.size, ∃ j : Fin t.size, label s i = label t j ∧
        ∃ k l : ℕ, lifted s i k = lifted t j l := by
  constructor
  · rintro ⟨n, m, h⟩
    obtain ⟨i, k, hn⟩ := s.covers n
    obtain ⟨j, l, hm⟩ := t.covers m
    rw [hn, hm] at h
    obtain ⟨hq, hf⟩ := (point_eq_iff he hker hmod s t i j k l).mp h
    exact ⟨i, j, hq, k, l, hf⟩
  · rintro ⟨i, j, hq, k, l, hf⟩
    exact ⟨index s i k, index t j l, (point_eq_iff he hker hmod s t i j k l).mpr ⟨hq, hf⟩⟩

end Q472.Geometry.Reduction
