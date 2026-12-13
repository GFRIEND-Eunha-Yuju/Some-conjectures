import Rose
import Occ
import CodeTrees

namespace Walsh.Rose
open Walsh.Code
open scoped Classical
noncomputable section
variable {α : Type}

/-- One copy of each branch for each occurrence in the forest. -/
def family (A : α → Branch) (s : Multiset α) (i : Occ s) := A i.item

def graft (A : α → Branch) (s : Multiset α) : Branch where
  V := Option (Arms (family A s))
  metric := roseMetric (family A s)
  finite := by unfold Arms; infer_instance
  start := none

def realise : ∀ h, (layer h).α → Branch
  | 0, _ => ⟨Unit, inferInstance, inferInstance, ()⟩
  | h+1, s => graft (realise h) s

/-- A tree with w vertices has unscaled diameter at most w−1. -/
def Radius (A : α → Branch) (w : α → ℕ) : Prop :=
  ∀ i, ∀ x y : (A i).V, dist x y + 1 ≤ (w i:ℝ)

theorem graft_bound {A : α → Branch} {w : α → ℕ} (hA : Radius A w)
    (s : Multiset α) (x y : (graft A s).V) :
    dist x y + 1 ≤ (((s.map w).sum + 1 : ℕ) : ℝ) := by
  revert x y
  change ∀ x y : Option (Arms (family A s)),
    roseDist (family A s) x y + 1 ≤ (((s.map w).sum + 1 : ℕ) : ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  have ray (i : Occ s) (x : (family A s i).V) :
      dist x (family A s i).start + 1 ≤ ((s.map w).sum:ℝ) :=
    (hA i.item x (A i.item).start).trans (Nat.cast_le.mpr (i.weight_le w))
  rintro (_|⟨i,x⟩) (_|⟨j,y⟩)
  · change (0:ℝ) + 1 ≤ _
    exact add_le_add_left (Nat.cast_nonneg _) _
  · exact add_le_add_left (ray j y) _
  · exact add_le_add_left (ray i x) _
  · change armDist (family A s) 1 ⟨i,x⟩ ⟨j,y⟩ + 1 ≤ _
    by_cases h : i = j
    · subst j
      rw [armDist_same]
      exact ((hA i.item x y).trans (Nat.cast_le.mpr (i.weight_le w))).trans
        (by linarith)
    · rw [armDist_ne _ _ h]
      have hxy : (w i.item:ℝ) + (w j.item:ℝ) ≤ ((s.map w).sum:ℝ) := by
        exact_mod_cast i.pair_le j h w
      have hx := hA i.item x (A i.item).start
      have hy := hA j.item y (A j.item).start
      unfold family at *
      linarith

theorem radius (h : ℕ) : Radius (realise h) (layer h).w := by
  induction h with
  | zero =>
    intro i x y
    have he : x = y := by exact @Subsingleton.elim Unit _ x y
    rw [he, dist_self]
    change (0:ℝ) + 1 ≤ (↑(1:ℕ) : ℝ)
    norm_num
  | succ h ih =>
    intro s x y
    exact graft_bound ih s x y

theorem arm_bound {A : α → Branch} {w : α → ℕ} (hA : Radius A w)
    (s : Multiset α) (x y : Arms (family A s)) :
    armDist (family A s) (1/2) x y + 1 ≤ ((s.map w).sum : ℝ) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases h : i = j
  · subst j
    rw [armDist_same]
    exact (hA i.item x y).trans (Nat.cast_le.mpr (i.weight_le w))
  · rw [armDist_ne _ _ h]
    have hxy : (w i.item:ℝ) + (w j.item:ℝ) ≤ ((s.map w).sum:ℝ) := by
      exact_mod_cast i.pair_le j h w
    have hx := hA i.item x (A i.item).start
    have hy := hA j.item y (A j.item).start
    unfold family at *
    linarith

def includeArms (A : α → Branch) (s t : Multiset α) :
    Arms (family A s) → Option (Arms (family A (s+t)))
  | ⟨i,x⟩ => some ⟨inc s t i,x⟩

theorem insert_dist (A : α → Branch) (s t : Multiset α) (x y : Arms (family A s)) :
    |armDist (family A s) (1/2) x y -
      roseDist (family A (s+t)) (includeArms A s t x) (includeArms A s t y)| ≤ 1 := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change |armDist _ _ _ _ - armDist (family A (s+t)) 1 ⟨inc s t i,x⟩ ⟨inc s t j,y⟩| ≤ 1
  by_cases h : i = j
  · subst j
    erw [armDist_same,armDist_same]
    change |dist x y - dist x y| ≤ 1
    simp
  · erw [armDist_ne _ _ h,armDist_ne _ _ ((inc s t).injective.ne h)]
    change |(dist x (A i.item).start + 1/2 + 1/2 + dist y (A j.item).start) -
      (dist x (A i.item).start + 1 + 1 + dist y (A j.item).start)| ≤ 1
    rw [abs_le]
    constructor <;> linarith

theorem insert_cover {A : α → Branch} {w : α → ℕ} (hA : Radius A w)
    (s t : Multiset α) (i : Occ s) (y : Option (Arms (family A (s+t)))) :
    ∃ x : Arms (family A s),
      roseDist (family A (s+t)) y (includeArms A s t x) ≤ (((t.map w).sum+1:ℕ):ℝ) := by
  cases y with
  | none =>
    refine ⟨⟨i,(A i.item).start⟩,?_⟩
    change dist (A i.item).start (A i.item).start + 1 ≤ _
    rw [dist_self,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_nonneg _) _
  | some y =>
    obtain ⟨j,y⟩ := y
    by_cases hj : j ∈ Set.range (inc s t)
    · obtain ⟨l,rfl⟩ := hj
      refine ⟨⟨l,y⟩,?_⟩
      change armDist (family A (s+t)) 1 ⟨inc s t l, y⟩ ⟨inc s t l,y⟩ ≤ _
      rw [armDist_same, dist_self]
      positivity
    · refine ⟨⟨i,(A i.item).start⟩,?_⟩
      have hne : j ≠ inc s t i := fun e => hj ⟨i,e.symm⟩
      change armDist (family A (s+t)) 1 ⟨j,y⟩ ⟨inc s t i,(A i.item).start⟩ ≤ _
      erw [armDist_ne _ _ hne]
      change dist y (A j.item).start + 1 + 1 + dist (A i.item).start (A i.item).start ≤ _
      rw [dist_self, Nat.cast_add, Nat.cast_one]
      have hjt := item_mem_of_not_range j hj
      have hwt : w j.item ≤ (t.map w).sum := by
        have he := Multiset.exists_cons_of_mem hjt
        obtain ⟨t',ht'⟩ := he
        conv_rhs => rw [ht',Multiset.map_cons,Multiset.sum_cons]
        omega
      have hw' : (w j.item:ℝ) ≤ ((t.map w).sum:ℝ) := by exact_mod_cast hwt
      have HH := hA j.item y (A j.item).start
      unfold family at *
      linarith

end
end Walsh.Rose
