import Q476.AlgoOrbit
import Q476.AlgoBounds
import Q476.GrowthReturn

/-! The section 6 curve check searches the finite component list.
The point type used by the algorithm embeds into the geometric space. -/

namespace Q476.Algo

structure BranchTests (X : Type*) (d : ℕ) where
  membership : Fin d → X → Bool
  positivePeriodic : Fin d → ℕ → Bool

variable {X : Type*} {d : ℕ}

namespace BranchTests

private def firstCertified (p : Fin d → Prop) [DecidablePred p] :
    List (Fin d) → Option {c : Fin d // p c}
  | [] => none
  | c :: cs => if h : p c then some ⟨c, h⟩ else firstCertified p cs

private theorem firstCertified_iff (p : Fin d → Prop) [DecidablePred p] (cs : List (Fin d)) :
    (firstCertified p cs).isSome = true ↔ ∃ c ∈ cs, p c := by
  induction cs with
  | nil => simp [firstCertified]
  | cons c cs ih =>
    by_cases h : p c
    · exact iff_of_true (by simp [firstCertified, h]) ⟨c, List.mem_cons_self, h⟩
    · rw [firstCertified, dif_neg h, ih]
      constructor
      · rintro ⟨a, ha, hp⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩
      · rintro ⟨a, ha, hp⟩
        rcases List.mem_cons.mp ha with heq | hmem
        · exact (h (heq ▸ hp)).elim
        · exact ⟨a, hmem, hp⟩

variable (t : BranchTests X d)

/-- Reject zero gaps and evaluate the orbit point once per candidate pair. -/
def witness (x : ℕ → X) (i j : ℕ) :
    Option {c : Fin d // 0 < j ∧ (t.membership c (x i) && t.positivePeriodic c j) = true} :=
  if 0 < j then
    let p := x i
    firstCertified (fun c : Fin d => 0 < j ∧ (t.membership c p && t.positivePeriodic c j) = true)
      (List.finRange d)
  else none

def hitPeriodic (x : ℕ → X) (i j : ℕ) : Bool :=
  (t.witness x i j).isSome

theorem hitPeriodic_iff (x : ℕ → X) (i j : ℕ) :
    t.hitPeriodic x i j = true ↔
      ∃ c : Fin d, 0 < j ∧ t.membership c (x i) = true ∧ t.positivePeriodic c j = true := by
  by_cases hj : 0 < j <;> simp [hitPeriodic, witness, hj, firstCertified_iff, Bool.and_eq_true]

def selected (x : ℕ → X) (i j : ℕ) (ok : t.hitPeriodic x i j = true) : Fin d :=
  ((t.witness x i j).get ok).val

theorem selected_spec (x : ℕ → X) (i j : ℕ) (ok : t.hitPeriodic x i j = true) :
    0 < j ∧ t.membership (t.selected x i j ok) (x i) = true ∧
      t.positivePeriodic (t.selected x i j ok) j = true := by
  simpa only [selected, Bool.and_eq_true] using ((t.witness x i j).get ok).property

/-- Call the curve algorithm for the selected component only. -/
def returns (x : ℕ → X) (hit : X → Bool)
    (data : ∀ i j, 0 < j → ∀ c, t.membership c (x i) = true →
      t.positivePeriodic c j = true → CurveReduction.Data x hit i j) :
    ReturnTests x hit where
  check := t.hitPeriodic x
  data := fun i j hj ok => data i j hj (t.selected x i j ok)
    (t.selected_spec x i j ok).2.1 (t.selected_spec x i j ok).2.2

end BranchTests

/-- Geometric inputs for the iterate on a fixed residue. A component may
also be an isolated point. Only infinite components can trigger a curve call. -/
structure BranchGeometry (t : BranchTests X d) (Y : Type*) [TopologicalSpace Y] where
  embed : X ↪ Y
  component : Fin d → Set Y
  domain : ℕ → Set Y
  iterate : ℕ → Y → Y
  closed : ∀ c, IsClosed (component c)
  proper : ∀ c, ∀ S : Set Y, S ⊆ component c → IsClosed S → S ≠ component c → S.Finite
  continuous : ∀ j, 0 < j → ContinuousOn (iterate j) (domain j)
  membership_iff : ∀ c p, t.membership c p = true ↔ embed p ∈ component c
  periodic_iff : ∀ c j, 0 < j → (t.positivePeriodic c j = true ↔
    (component c).Infinite ∧ (component c ∩ domain j).Nonempty ∧
    Set.MapsTo (iterate j) (component c ∩ domain j) (component c) ∧
    component c ⊆ closure (iterate j '' (component c ∩ domain j)))

namespace BranchGeometry

variable {t : BranchTests X d} {Y : Type*} [TopologicalSpace Y] (geo : BranchGeometry t Y)

theorem selected_geometry (x : ℕ → X) (i j : ℕ) (ok : t.hitPeriodic x i j = true) :
    let c := t.selected x i j ok
    0 < j ∧ geo.embed (x i) ∈ geo.component c ∧ (geo.component c).Infinite ∧
      (geo.component c ∩ geo.domain j).Nonempty ∧
      Set.MapsTo (geo.iterate j) (geo.component c ∩ geo.domain j) (geo.component c) ∧
      geo.component c ⊆ closure (geo.iterate j '' (geo.component c ∩ geo.domain j)) := by
  obtain ⟨hj, hm, hp⟩ := t.selected_spec x i j ok
  exact ⟨hj, (geo.membership_iff _ _).mp hm, (geo.periodic_iff _ _ hj).mp hp⟩

/-- This has the detection signature of RealEstimates with boolean membership. -/
theorem detect (x : ℕ → X)
    (legal : ∀ i j : ℕ, 0 < j → geo.embed (x i) ∈ geo.domain j)
    (orbit : ∀ i j : ℕ, 0 < j → geo.iterate j (geo.embed (x i)) = geo.embed (x (i+j))) :
    Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | t.membership c (x i) = true ∧ t.membership c (x (i+j)) = true}.Infinite →
      ∃ i : ℕ, t.hitPeriodic x i j = true := by
  intro inj c j hj infinite
  refine Q476.Growth.detect_of_dense_returns
    (x := fun i => geo.embed (x i)) (component := geo.component) (domain := geo.domain)
    (iterate := geo.iterate) (curveCheck := t.hitPeriodic x)
    geo.closed geo.proper legal orbit geo.continuous ?_
    (fun _ _ eq => inj (geo.embed.injective eq)) c j hj ?_
  · intro a ha i gap hgap hm hd maps dominant
    exact (t.hitPeriodic_iff x i gap).mpr
      ⟨a, hgap, (geo.membership_iff a (x i)).mpr hm,
        (geo.periodic_iff a gap hgap).mpr ⟨ha, ⟨geo.embed (x i), hm, hd⟩, maps, dominant⟩⟩
  · apply infinite.mono
    intro i hi
    exact ⟨(geo.membership_iff c (x i)).mp hi.1, (geo.membership_iff c (x (i+j))).mp hi.2⟩

/-- For the k-th iterate a gap j contains k*j successive steps of the
original partial map. Compatibility is used only at reached points. -/
theorem detect_residue (f : X → Option X) (P : X) (h : OrbitDefined f P) (k r : ℕ)
    (compatible : ∀ i j : ℕ, 0 < j → ∀ Q,
      partialIterate f (k*j) (orbitPoint f P h (k*i+r)) = some Q →
      geo.embed (orbitPoint f P h (k*i+r)) ∈ geo.domain j ∧
      geo.iterate j (geo.embed (orbitPoint f P h (k*i+r))) = geo.embed Q) :
    Function.Injective (fun i => orbitPoint f P h (k*i+r)) →
      ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | t.membership c (orbitPoint f P h (k*i+r)) = true ∧
        t.membership c (orbitPoint f P h (k*(i+j)+r)) = true}.Infinite →
      ∃ i : ℕ, t.hitPeriodic (fun m => orbitPoint f P h (k*m+r)) i j = true := by
  have actual (i j : ℕ) : partialIterate f (k*j) (orbitPoint f P h (k*i+r)) =
      some (orbitPoint f P h (k*(i+j)+r)) := by
    rw [Nat.mul_add, Nat.add_right_comm (k*i) (k*j) r]
    exact orbitPoint_iterate f P h (k*i+r) (k*j)
  exact geo.detect (fun i => orbitPoint f P h (k*i+r))
    (fun i j hj => (compatible i j hj _ (actual i j)).1)
    (fun i j hj => (compatible i j hj _ (actual i j)).2)

end BranchGeometry
end Q476.Algo
