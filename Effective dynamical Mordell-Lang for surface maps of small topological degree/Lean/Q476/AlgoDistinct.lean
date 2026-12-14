import Q476.AlgoConstructible

/-! A pair of independent solutions with different specified projections. -/

namespace Q476.Algo.DNF

variable {σ ι : Type} {K : Type*} [Field K]

/-- All listed output coordinates agree between the two copies. -/
def equalProjection (target : ι → σ) (indices : List ι) : DNF (σ ⊕ σ) K :=
  [⟨indices.map (fun i => .add (.var (.inl (target i)))
    (.mul (.const (-1)) (.var (.inr (target i))))), []⟩]

theorem holds_equalProjection (target : ι → σ) (indices : List ι) (z : σ ⊕ σ → K) :
    Holds (equalProjection target indices) z ↔
      ∀ i ∈ indices, z (.inl (target i)) = z (.inr (target i)) := by
  simp [Holds, Clause.Holds, equalProjection, PolyExpr.value, ← sub_eq_add_neg, sub_eq_zero]

/-- Auxiliary coordinates of the two paths are disjoint. -/
def distinctOn (F : DNF σ K) (target : ι → σ) (indices : List ι) : DNF (σ ⊕ σ) K :=
  inter (inter (rename Sum.inl F) (rename Sum.inr F)) (compl (equalProjection target indices))

theorem holds_distinctOn (F : DNF σ K) (target : ι → σ) (indices : List ι)
    (z : σ ⊕ σ → K) :
    Holds (distinctOn F target indices) z ↔
      Holds F (fun s => z (.inl s)) ∧ Holds F (fun s => z (.inr s)) ∧
      ¬ ∀ i ∈ indices, z (.inl (target i)) = z (.inr (target i)) := by
  rw [distinctOn, holds_inter, holds_inter, holds_rename, holds_rename,
    holds_compl, holds_equalProjection, and_assoc]

theorem distinctOn_iff (F : DNF σ K) (target : ι → σ) (indices : List ι)
    (cover : ∀ i, i ∈ indices) :
    (∃ z, Holds (distinctOn F target indices) z) ↔
      ∃ x y : σ → K, Holds F x ∧ Holds F y ∧
        (fun i => x (target i)) ≠ (fun i => y (target i)) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hx, hy, hne⟩ := (holds_distinctOn F target indices z).mp hz
    refine ⟨fun s => z (.inl s), fun s => z (.inr s), hx, hy, ?_⟩
    intro heq
    exact hne (fun i _ => congrFun heq i)
  · rintro ⟨x, y, hx, hy, hne⟩
    refine ⟨Sum.elim x y, (holds_distinctOn F target indices (Sum.elim x y)).mpr ⟨hx, hy, ?_⟩⟩
    intro heq
    exact hne (funext fun i => heq i (cover i))

variable (zeroSystem : ∀ {υ : Type} [Fintype υ] [DecidableEq υ],
  List (PolyExpr υ K) → Bool)
variable [Fintype σ] [DecidableEq σ]

def distinctSatOn (F : DNF σ K) (target : ι → σ) (indices : List ι) : Bool :=
  sat (@zeroSystem) (distinctOn F target indices)

variable (correct : ∀ {υ : Type} [Fintype υ] [DecidableEq υ] (ps : List (PolyExpr υ K)),
  zeroSystem ps = true ↔ ∃ x : υ → K, ∀ p ∈ ps, p.value x = 0)

include correct in
theorem distinctSatOn_iff (F : DNF σ K) (target : ι → σ) (indices : List ι)
    (cover : ∀ i, i ∈ indices) :
    distinctSatOn (@zeroSystem) F target indices = true ↔
      ∃ x y : σ → K, Holds F x ∧ Holds F y ∧
        (fun i => x (target i)) ≠ (fun i => y (target i)) :=
  (sat_iff (@zeroSystem) (@correct) (distinctOn F target indices)).trans
    (distinctOn_iff F target indices cover)

variable [Fintype ι] [LinearOrder ι]

def distinctFormula (F : DNF σ K) (target : ι → σ) : DNF (σ ⊕ σ) K :=
  distinctOn F target ((Finset.univ : Finset ι).sort (· ≤ ·))

def distinctSat (F : DNF σ K) (target : ι → σ) : Bool :=
  sat (@zeroSystem) (distinctFormula F target)

include correct in
theorem distinctSat_iff (F : DNF σ K) (target : ι → σ) :
    distinctSat (@zeroSystem) F target = true ↔
      ∃ x y : σ → K, Holds F x ∧ Holds F y ∧
        (fun i => x (target i)) ≠ (fun i => y (target i)) := by
  exact distinctSatOn_iff (@zeroSystem) (@correct) F target
    ((Finset.univ : Finset ι).sort (· ≤ ·)) (by intro i; simp)

end Q476.Algo.DNF
