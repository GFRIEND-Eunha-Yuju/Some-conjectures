import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! Integer supporting weights for a finite Galois orbit in the exponent lattice (§7).
The endpoints of a shortest chord are the only maximizers of a single integral
weight. This construction also applies to a two-point orbit in rank one. -/

namespace Q474.Counter

variable (G : Type*) [Group G] [Fintype G] {A ι : Type*}
  [AddCommGroup A] [DistribMulAction G A] [Fintype ι]
  (coord : ι → A →+ ℤ)

/-- Sum over the group to keep the invariant form integral. -/
private def orbitForm (x : A) : A →+ ℤ where
  toFun y := ∑ g : G, ∑ i : ι, coord i (g • x) * coord i (g • y)
  map_zero' := by simp
  map_add' y z := by simp only [smul_add, map_add, mul_add, Finset.sum_add_distrib]

private theorem orbitForm_comm (x y : A) :
    orbitForm G coord x y = orbitForm G coord y x := by
  change (∑ g : G, ∑ i : ι, coord i (g • x) * coord i (g • y)) =
    ∑ g : G, ∑ i : ι, coord i (g • y) * coord i (g • x)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem orbitForm_invariant (g : G) (x : A) :
    orbitForm G coord (g • x) (g • x) = orbitForm G coord x x := by
  change (∑ h : G, ∑ i : ι, coord i (h • g • x) * coord i (h • g • x)) =
    ∑ h : G, ∑ i : ι, coord i (h • x) * coord i (h • x)
  simpa only [Equiv.coe_mulRight, mul_smul] using
    Equiv.sum_comp (Equiv.mulRight g) (fun h => ∑ i : ι, coord i (h • x) * coord i (h • x))

private theorem orbitForm_pos (x : A) (h : ∃ i, coord i x ≠ 0) :
    0 < orbitForm G coord x x := by
  obtain ⟨i, hi⟩ := h
  change 0 < ∑ g : G, ∑ j : ι, coord j (g • x) * coord j (g • x)
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    ⟨1, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
  rw [one_smul]
  exact mul_self_pos.mpr hi

variable (s : Finset A)
  (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i, coord i x ≠ coord i y)
  (trans : ∀ x ∈ s, ∀ y ∈ s, ∃ g : G, g • x = y)

include trans in
private theorem orbitForm_diag {x y : A} (hx : x ∈ s) (hy : y ∈ s) :
    orbitForm G coord x x = orbitForm G coord y y := by
  obtain ⟨g, rfl⟩ := trans x hx y hy
  exact (orbitForm_invariant G coord g x).symm

include sep trans

private theorem orbitForm_strict {x y : A} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    orbitForm G coord x y < orbitForm G coord x x := by
  obtain ⟨i, hi⟩ := sep x hx y hy hne
  have hp := orbitForm_pos G coord (x - y) ⟨i, by rw [map_sub]; exact sub_ne_zero.mpr hi⟩
  rw [map_sub, orbitForm_comm G coord (x - y) x, orbitForm_comm G coord (x - y) y,
    map_sub, map_sub, orbitForm_comm G coord y x, ← orbitForm_diag G coord s trans hx hy] at hp
  omega

/-- Every support element is exposed by an additive integer weight. -/
theorem orbit_exposed_point (x : A) (hx : x ∈ s) :
    ∃ w : A →+ ℤ, ∀ y ∈ s, y ≠ x → w y < w x := by
  exact ⟨orbitForm G coord x, fun _ hy hne =>
    orbitForm_strict G coord s sep trans hx hy hne.symm⟩

/-- No support element is a strict rational average of two other elements. -/
theorem orbit_no_between {x y z : A} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hzy : z ≠ y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a • x + b • z ≠ (a + b) • y := by
  obtain ⟨w, hw⟩ := orbit_exposed_point G coord s sep trans y hy
  intro he
  have he' := congrArg w he
  simp only [add_nsmul, map_add, map_nsmul, nsmul_eq_mul] at he'
  have h₁ := mul_lt_mul_of_pos_left (hw x hx hxy) (show 0 < (a : ℤ) by omega)
  have h₂ := mul_lt_mul_of_pos_left (hw z hz hzy) (show 0 < (b : ℤ) by omega)
  exact (add_lt_add h₁ h₂).ne he'

/-- A shortest chord joining different labels is exposed. A third point has a
different label from at least one endpoint, so its distance to that endpoint
is at least the chord length. Its distance to the other endpoint is positive. -/
theorem orbit_exposed_pair_distinct_labels {B : Type*} (label : A → B)
    (hdiff : ∃ x ∈ s, ∃ y ∈ s, label x ≠ label y) :
    ∃ (w : A →+ ℤ) (x y : A), x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ label x ≠ label y ∧ w x = w y ∧
      ∀ z ∈ s, z ≠ x → z ≠ y → w z < w x := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hdiff
  let pairs := s.offDiag.filter (fun p => label p.1 ≠ label p.2)
  have hn : pairs.Nonempty := ⟨(a, b), Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨ha, hb, fun h => hab (congrArg label h)⟩, hab⟩⟩
  obtain ⟨⟨x, y⟩, hpair, hmax⟩ := pairs.exists_max_image
    (fun p => orbitForm G coord p.1 p.2) hn
  obtain ⟨hxy, hlabel⟩ := Finset.mem_filter.mp hpair
  change label x ≠ label y at hlabel
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  have hd : orbitForm G coord x x = orbitForm G coord y y :=
    orbitForm_diag G coord s trans hx hy
  refine ⟨orbitForm G coord (x + y), x, y, hx, hy, hne, hlabel, ?_, ?_⟩
  · rw [orbitForm_comm G coord (x + y) x, orbitForm_comm G coord (x + y) y,
      map_add, map_add, orbitForm_comm G coord y x, hd, add_comm]
  · intro z hz hzx hzy
    rw [orbitForm_comm G coord (x + y) z, orbitForm_comm G coord (x + y) x,
      map_add, map_add]
    have hzdiag : orbitForm G coord z z = orbitForm G coord x x :=
      orbitForm_diag G coord s trans hz hx
    by_cases he : label z = label x
    · have h₁ : orbitForm G coord z x < orbitForm G coord z z :=
        orbitForm_strict G coord s sep trans hz hx hzx
      have h₂ : orbitForm G coord z y ≤ orbitForm G coord x y :=
        hmax (z, y) (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hz, hy, hzy⟩,
          fun h => hlabel (he.symm.trans h)⟩)
      omega
    · have h₁ : orbitForm G coord z x ≤ orbitForm G coord x y :=
        hmax (z, x) (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hz, hx, hzx⟩, he⟩)
      have h₂ : orbitForm G coord z y < orbitForm G coord z z :=
        orbitForm_strict G coord s sep trans hz hy hzy
      omega

/-- Taking the identity label exposes a shortest chord of the whole orbit. -/
theorem orbit_exposed_pair (hcard : 1 < s.card) :
    ∃ (w : A →+ ℤ) (x y : A), x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ w x = w y ∧
      ∀ z ∈ s, z ≠ x → z ≠ y → w z < w x := by
  obtain ⟨w, x, y, hx, hy, hne, _, heq, hstrict⟩ :=
    orbit_exposed_pair_distinct_labels G coord s sep trans id (Finset.one_lt_card.mp hcard)
  exact ⟨w, x, y, hx, hy, hne, heq, hstrict⟩

end Q474.Counter
