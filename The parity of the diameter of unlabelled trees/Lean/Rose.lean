import Mathlib

/-! Metrics obtained by joining a family of rooted spaces. A half-edge at each
root produces the edge-centred metric. With edges of length one the common
endpoint is included, giving the vertex-centred metric. -/

namespace Walsh.Rose
noncomputable section

structure Branch where
  V : Type
  metric : MetricSpace V
  finite : Finite V
  start : V

attribute [instance] Branch.metric Branch.finite

variable {ι : Type}

abbrev Arms (B : ι → Branch) := Σ i : ι, (B i).V

variable [DecidableEq ι] (B : ι → Branch) (d : ℝ)

def armDist (x y : Arms B) : ℝ :=
  if h : x.1 = y.1 then dist (h ▸ x.2 : (B y.1).V) y.2
  else dist x.2 (B x.1).start + d + d + dist y.2 (B y.1).start

@[simp] theorem armDist_same (i : ι) (x y : (B i).V) :
    armDist B d ⟨i,x⟩ ⟨i,y⟩ = dist x y := by
  simp [armDist]

theorem armDist_ne {i j : ι} (h : i ≠ j) (x : (B i).V) (y : (B j).V) :
    armDist B d ⟨i,x⟩ ⟨j,y⟩ =
      dist x (B i).start + d + d + dist y (B j).start := by
  simp [armDist,h]

theorem armDist_self (x : Arms B) : armDist B d x x = 0 := by
  obtain ⟨i,x⟩ := x
  rw [armDist_same,dist_self]

theorem armDist_comm (x y : Arms B) : armDist B d x y = armDist B d y x := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases hij : i = j
  · subst j
    rw [armDist_same, armDist_same, dist_comm]
  · rw [armDist_ne B d hij, armDist_ne B d (Ne.symm hij)]
    ring

theorem armDist_eq_zero (hd : 0 < d) (x y : Arms B) (h : armDist B d x y = 0) :
    x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases hij : i = j
  · subst j
    rw [armDist_same, dist_eq_zero] at h
    rw [h]
  · rw [armDist_ne B d hij] at h
    linarith [show 0 ≤ dist x (B i).start from dist_nonneg,
      show 0 ≤ dist y (B j).start from dist_nonneg]

theorem armDist_triangle (hd : 0 < d) (x y z : Arms B) :
    armDist B d x z ≤ armDist B d x y + armDist B d y z := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp only [armDist_same]
      exact dist_triangle _ _ _
    · rw [armDist_ne B d hik, armDist_same, armDist_ne B d hik]
      linarith [dist_triangle x y (B i).start]
  · by_cases hik : i = k
    · subst k
      rw [armDist_same, armDist_ne B d hij, armDist_ne B d (Ne.symm hij)]
      have hx := dist_triangle x (B i).start z
      rw [dist_comm (B i).start z] at hx
      linarith [show 0 ≤ dist y (B j).start from dist_nonneg]
    · by_cases hjk : j = k
      · subst k
        rw [armDist_ne B d hij, armDist_ne B d hij, armDist_same]
        have hz := dist_triangle z y (B j).start
        rw [dist_comm z y] at hz
        linarith
      · rw [armDist_ne B d hik, armDist_ne B d hij, armDist_ne B d hjk]
        linarith [show 0 ≤ dist y (B j).start from dist_nonneg]

@[instance_reducible] def armMetric (hd : 0 < d) : MetricSpace (Arms B) where
  dist := armDist B d
  dist_self := armDist_self B d
  dist_comm := armDist_comm B d
  dist_triangle := armDist_triangle B d hd
  eq_of_dist_eq_zero := fun {x y} h => armDist_eq_zero B d hd x y h

def roseDist : Option (Arms B) → Option (Arms B) → ℝ
  | none, none => 0
  | none, some x => dist x.2 (B x.1).start + 1
  | some x, none => dist x.2 (B x.1).start + 1
  | some x, some y => armDist B 1 x y

@[simp] theorem roseDist_some (x y : Arms B) :
    roseDist B (some x) (some y) = armDist B 1 x y := rfl

@[simp] theorem roseDist_root (x : Arms B) :
    roseDist B (some x) none = dist x.2 (B x.1).start + 1 := rfl

@[simp] theorem roseDist_root' (x : Arms B) :
    roseDist B none (some x) = dist x.2 (B x.1).start + 1 := rfl

theorem roseDist_self (x : Option (Arms B)) : roseDist B x x = 0 := by
  cases x with
  | none => rfl
  | some x => exact armDist_self B 1 x

theorem roseDist_comm (x y : Option (Arms B)) : roseDist B x y = roseDist B y x := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · exact armDist_comm B 1 _ _

theorem roseDist_eq_zero (x y : Option (Arms B)) (h : roseDist B x y = 0) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i y
    rw [roseDist_root'] at h
    linarith [show 0 ≤ dist y.2 (B y.1).start from dist_nonneg]
  · rename_i x
    rw [roseDist_root] at h
    linarith [show 0 ≤ dist x.2 (B x.1).start from dist_nonneg]
  · exact congrArg some (armDist_eq_zero B 1 one_pos _ _ h)

theorem roseDist_triangle_root (x y : Arms B) :
    roseDist B (some x) none ≤ roseDist B (some x) (some y) + roseDist B (some y) none := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  simp only [roseDist_root, roseDist_some]
  by_cases h : i = j
  · subst j
    rw [armDist_same]
    linarith [dist_triangle x y (B i).start]
  · rw [armDist_ne B 1 h]
    linarith [show 0 ≤ dist y (B j).start from dist_nonneg]

theorem roseDist_triangle (x y z : Option (Arms B)) :
    roseDist B x z ≤ roseDist B x y + roseDist B y z := by
  cases x <;> cases y <;> cases z
  · simp [roseDist_self]
  · rw [roseDist_self B none, zero_add]
  · rename_i y
    rw [roseDist_self B none, roseDist_root, roseDist_root']
    positivity
  · rename_i y z
    rw [roseDist_comm B none (some z), roseDist_comm B none (some y),
      roseDist_comm B (some y) (some z), add_comm]
    exact roseDist_triangle_root B z y
  · rw [roseDist_self B none, add_zero]
  · rename_i x z
    obtain ⟨i,x⟩ := x
    obtain ⟨k,z⟩ := z
    simp only [roseDist_some, roseDist_root, roseDist_root']
    by_cases h : i = k
    · subst k
      rw [armDist_same]
      have hx := dist_triangle x (B i).start z
      rw [dist_comm (B i).start z] at hx
      linarith
    · rw [armDist_ne B 1 h]
      linarith
  · exact roseDist_triangle_root B _ _
  · exact armDist_triangle B 1 one_pos _ _ _

@[instance_reducible] def roseMetric : MetricSpace (Option (Arms B)) where
  dist := roseDist B
  dist_self := roseDist_self B
  dist_comm := roseDist_comm B
  dist_triangle := roseDist_triangle B
  eq_of_dist_eq_zero := fun {x y} h => roseDist_eq_zero B x y h

end
end Walsh.Rose

