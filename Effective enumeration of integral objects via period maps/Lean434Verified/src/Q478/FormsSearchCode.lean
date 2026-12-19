import Q478.FormsEnumeration
import Mathlib

namespace Q478.Forms

theorem primrecAllRows {X Y : Type*} [Primcodable X] [Primcodable Y]
    {f : X → List Y} {p : X → Y → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun x => (f x).all (p x)) := by
  have fold : Primrec (fun x => (f x).foldr (fun y b => p x y && b) true) :=
    Primrec.list_foldr (h := fun x (q : Y × Bool) => p x q.1 && q.2) hf
      (Primrec.const true) (Primrec.and.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine fold.of_eq fun x => ?_
  induction f x with
  | nil => rfl
  | cons y ys ih => rw [List.foldr_cons, ih, List.all_cons]

/-- Each input row contains the candidate number and all its Boolean checks. -/
def searchCocycleCodes (rows : List (ℕ × List Bool)) : List ℕ :=
  rows.filterMap fun row => if row.2.all id = true then some row.1 else none

theorem primrec_searchCocycleCodes : Primrec searchCocycleCodes := by
  have checks : Primrec (fun row : ℕ × List Bool => row.2.all id) :=
    primrecAllRows Primrec.snd Primrec₂.right
  unfold searchCocycleCodes
  refine Primrec.listFilterMap (g := fun _ (row : ℕ × List Bool) =>
    if row.2.all id = true then some row.1 else none) Primrec.id ?_
  exact Primrec.ite (Primrec.eq.comp (checks.comp Primrec.snd) (Primrec.const true))
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)

theorem mem_searchCocycleCodes (rows : List (ℕ × List Bool)) (n : ℕ) :
    n ∈ searchCocycleCodes rows ↔ ∃ bits, (n, bits) ∈ rows ∧ bits.all id = true := by
  unfold searchCocycleCodes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, bits⟩, hm, he⟩
    by_cases h : bits.all id = true
    · have e : m = n := by simpa [h] using he
      exact ⟨bits, e ▸ hm, h⟩
    · simp [h] at he
  · rintro ⟨bits, hm, h⟩
    exact ⟨(n, bits), hm, by simp [h]⟩

variable {G : Type*} [Group G] [Fintype G] {A : G → Type*} [∀ s, DecidableEq (A s)]

noncomputable def cocycleChecks (prodArrow : ∀ s t : G, A s → A t → A (s * t))
    (a : ∀ s, A s) : List Bool :=
  (Finset.univ : Finset (G × G)).toList.map fun p =>
    decide (a (p.1 * p.2) = prodArrow p.1 p.2 (a p.1) (a p.2))

theorem cocycleChecks_iff (prodArrow : ∀ s t : G, A s → A t → A (s * t))
    (a : ∀ s, A s) :
    (cocycleChecks prodArrow a).all id = true ↔ ArrowCocycle prodArrow a := by
  simp [cocycleChecks, List.all_eq_true, ArrowCocycle, Prod.forall]

theorem mem_searchCocycleCodes_iff (prodArrow : ∀ s t : G, A s → A t → A (s * t))
    (candidate : ℕ → ∀ s, A s) (indices : List ℕ) (n : ℕ) :
    n ∈ searchCocycleCodes (indices.map fun i => (i, cocycleChecks prodArrow (candidate i))) ↔
      n ∈ indices ∧ ArrowCocycle prodArrow (candidate n) := by
  rw [mem_searchCocycleCodes]
  constructor
  · rintro ⟨bits, hm, h⟩
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hi, (cocycleChecks_iff _ _).mp h⟩
  · rintro ⟨hn, h⟩
    exact ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, (cocycleChecks_iff _ _).mpr h⟩

end Q478.Forms
