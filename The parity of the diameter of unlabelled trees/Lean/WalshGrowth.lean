import WalshBranch
import Scale
import WalshObservables

namespace Walsh.Rose
open Walsh.Code GromovHausdorff
open scoped Classical
noncomputable section

private theorem has_arms {α : Type} (p : Sym2 α) :
    Nonempty (Occ p.toMultiset) := by
  apply occ_nonempty
  induction p using Sym2.inductionOn with
  | _ x y =>
    change x ::ₘ y ::ₘ (0 : Multiset α) ≠ 0
    simp

private theorem has_nodes {α : Type} (A : α → Branch) (p : Sym2 α) :
    Nonempty (Arms (family A p.toMultiset)) := by
  obtain ⟨i⟩ := has_arms p
  exact ⟨⟨i,(A i.item).start⟩⟩

/-- Distances on the two halves include a half-edge on each side of the centre. -/
def edgeSpace (h : ℕ) (p : Sym2 (layer h).α) : GHSpace :=
  let B := family (realise h) p.toMultiset
  letI : MetricSpace (Arms B) := armMetric B (1/2) (by norm_num)
  letI : Nonempty (Arms B) := has_nodes (realise h) p
  scaled (Arms B) (p.toMultiset.map (layer h).w).sum

/-- The vertex at the centre is retained and all its edges have unit length. -/
def vertexSpace (h : ℕ) (s : Multiset (layer h).α) : GHSpace :=
  let B := family (realise h) s
  letI : MetricSpace (Option (Arms B)) := roseMetric B
  scaled (Option (Arms B)) ((s.map (layer h).w).sum + 1)

theorem pair_weight {h m : ℕ} {p : Sym2 (layer h).α} (hp : p ∈ bicentric h m) :
    (p.toMultiset.map (layer h).w).sum = m ∧ 0 < m := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨i,hi,hx,hy⟩ := (mem_pairs _ _ _ _).mp hp
    have he := ((exact_mem _ _ _).mp hx).1
    have he' := ((exact_mem _ _ _).mp hy).1
    have hx' := (layer h).pos x
    change (((x ::ₘ y ::ₘ 0 : Multiset (layer h).α).map (layer h).w).sum = _) ∧ _
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.map_zero,Multiset.sum_zero]
    omega

theorem test_insertion (f : GHSpace → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ p, f p ∈ Set.Icc 0 1)
    (hlip : ∀ p q, |f p - f q| ≤ L * dist p q)
    (n h k : ℕ) (hk : k ≤ n) (p : Sym2 (layer h).α) (hp : p ∈ bicentric h (n-k))
    (s : Multiset (layer h).α) (hs : s ∈ root (layer h).full k) :
    |f (vertexSpace h (p.toMultiset + s)) - f (edgeSpace h p)| ≤ metricErr L n k := by
  obtain ⟨hsize,hm⟩ := pair_weight hp
  have hks : (s.map (layer h).w).sum + 1 = k := by
    exact ((root_mem (layer h).w (layer h).full (fun _ => True) (layer h).pos
      (by simpa using (layer h).mem) k s).mp hs).1
  have hns : ((p.toMultiset+s).map (layer h).w).sum + 1 = n := by
    rw [Multiset.map_add,Multiset.sum_add]
    omega
  let A := realise h
  let B := family A p.toMultiset
  let D := family A (p.toMultiset + s)
  letI : MetricSpace (Arms B) := armMetric B (1/2) (by norm_num)
  letI : Nonempty (Arms B) := has_nodes A p
  letI : MetricSpace (Option (Arms D)) := roseMetric D
  change |f (scaled (Option (Arms D)) (((p.toMultiset+s).map (layer h).w).sum + 1)) -
    f (scaled (Arms B) (p.toMultiset.map (layer h).w).sum)| ≤ _
  rw [hns,hsize]
  refine scaled_test (show k < n by omega)
    (X := Arms B) (Y := Option (Arms D)) (includeArms A p.toMultiset s)
    ?_ ?_ ?_ f hL hf hlip
  · intro x y
    have hxy := arm_bound (radius h) p.toMultiset x y
    rw [hsize] at hxy
    change armDist (family (realise h) p.toMultiset) (1/2) x y ≤ (n:ℝ)
    have hmn : ((n-k:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n k
    linarith
  · exact insert_dist A p.toMultiset s
  · intro y
    obtain ⟨i⟩ := has_arms p
    have t := insert_cover (radius h) p.toMultiset s i y
    rw [hks] at t
    exact t

end
end Walsh.Rose
