import Mathlib

/-!
# Q476. A finite partition of the standard exponents

Truncation at a common coordinate bound preserves all the divisibility
tests. Each surviving truncated vector contributes an orthant, with
independent increments precisely at the saturated coordinates.
-/

namespace Q476.GeomCells

variable {σ : Type*} {M : ℕ}

def Standard (A : Finset (σ → ℕ)) (f : σ → ℕ) : Prop :=
  ∀ a ∈ A, ¬ a ≤ f

def cap [Fintype σ] (A : Finset (σ → ℕ)) : ℕ :=
  A.sup fun a => Finset.univ.sup a

theorem le_cap [Fintype σ] (A : Finset (σ → ℕ)) :
    ∀ a ∈ A, ∀ i, a i ≤ cap A := by
  intro a ha i
  exact (Finset.le_sup (f := a) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun b : σ → ℕ => Finset.univ.sup b) ha)

def clip (M : ℕ) (f : σ → ℕ) (i : σ) : Fin (M + 1) :=
  ⟨min (f i) M, Nat.lt_succ_of_le (min_le_right _ _)⟩

def base (c : σ → Fin (M + 1)) (i : σ) : ℕ := (c i).val

abbrev Free (c : σ → Fin (M + 1)) := {i : σ // (c i).val = M}

abbrev Cell (A : Finset (σ → ℕ)) (M : ℕ) :=
  {c : σ → Fin (M + 1) // Standard A (base c)}

def expand (c : σ → Fin (M + 1)) (x : Free c → ℕ) (i : σ) : ℕ :=
  base c i + if h : (c i).val = M then x ⟨i, h⟩ else 0

def extra (M : ℕ) (f : σ → ℕ) (i : Free (clip M f)) : ℕ :=
  f i.val - M

theorem standard_clip_iff (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (f : σ → ℕ) :
    Standard A (base (clip M f)) ↔ Standard A f := by
  constructor
  · intro hc a ha h
    exact hc a ha (fun i => le_min (h i) (hM a ha i))
  · intro hf a ha h
    exact hf a ha (fun i => (h i).trans (min_le_left (f i) M))

theorem clip_expand (c : σ → Fin (M + 1)) (x : Free c → ℕ) :
    clip M (expand c x) = c := by
  funext i
  apply Fin.ext
  change min (expand c x i) M = (c i).val
  by_cases h : (c i).val = M
  · rw [expand, dif_pos h, base]
    omega
  · rw [expand, dif_neg h, add_zero, base]
    exact min_eq_left (Nat.le_of_lt_succ (c i).isLt)

theorem expand_clip (M : ℕ) (f : σ → ℕ) :
    expand (clip M f) (extra M f) = f := by
  funext i
  by_cases h : (clip M f i).val = M
  · rw [expand, dif_pos h]
    change min (f i) M + (f i - M) = f i
    omega
  · rw [expand, dif_neg h, add_zero]
    change min (f i) M = f i
    change min (f i) M ≠ M at h
    omega

theorem standard_expand_iff (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : σ → Fin (M + 1)) (x : Free c → ℕ) :
    Standard A (expand c x) ↔ Standard A (base c) := by
  rw [← standard_clip_iff A M hM (expand c x), clip_expand]

def toStandard (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M)
    (z : Σ c : Cell A M, Free c.val → ℕ) : {f // Standard A f} :=
  ⟨expand z.1.val z.2, (standard_expand_iff A M hM z.1.val z.2).mpr z.1.prop⟩

theorem toStandard_injective (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) :
    Function.Injective (toStandard A M hM) := by
  rintro ⟨c, x⟩ ⟨d, y⟩ hxy
  have he : expand c.val x = expand d.val y := congrArg Subtype.val hxy
  have hcd : c = d := by
    apply Subtype.ext
    exact (clip_expand c.val x).symm.trans
      ((congrArg (clip M) he).trans (clip_expand d.val y))
  subst d
  have h : x = y := by
    funext i
    have hi := congrFun he i.val
    simp only [expand, dif_pos i.prop] at hi
    exact Nat.add_left_cancel hi
  rw [h]

/-- With finitely many variables the outer type is finite. The maps in
the equivalence work without this extra hypothesis. -/
def standardEquiv (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) :
    {f // Standard A f} ≃ Σ c : Cell A M, Free c.val → ℕ where
  toFun f := ⟨⟨clip M f.val, (standard_clip_iff A M hM f.val).mpr f.prop⟩, extra M f.val⟩
  invFun := toStandard A M hM
  left_inv f := Subtype.ext (expand_clip M f.val)
  right_inv z := toStandard_injective A M hM (Subtype.ext (expand_clip M (expand z.1.val z.2)))

theorem standardEquiv_symm_apply (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (z : Σ c : Cell A M, Free c.val → ℕ) :
    ((standardEquiv A M hM).symm z).val = expand z.1.val z.2 :=
  rfl

/-- Every exponent supported in the free coordinates is standard. -/
theorem standard_of_support (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) (f : σ → ℕ)
    (hf : ∀ i, (c.val i).val ≠ M → f i = 0) : Standard A f := by
  intro a ha h
  apply c.prop a ha
  intro i
  change a i ≤ (c.val i).val
  by_cases hi : (c.val i).val = M
  · exact (hM a ha i).trans hi.ge
  · exact (h i).trans ((hf i hi).le.trans (Nat.zero_le _))

theorem standard_embDomain (A : Finset (σ → ℕ)) (M : ℕ)
    (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) (x : Free c.val →₀ ℕ) :
    Standard A (Finsupp.embDomain
      (Function.Embedding.subtype (fun i => (c.val i).val = M)) x) := by
  apply standard_of_support A M hM c
  intro i hi
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  exact hi k.prop

/-- Degree in a block separates into the base degree and the sum of
increments in that block, including when its free part is empty. -/
theorem sum_expand [Fintype σ] (block : σ → Fin 3) (c : σ → Fin (M + 1))
    (x : Free c → ℕ) (j : Fin 3) :
    (∑ i : {i : σ // block i = j}, expand c x i.val) =
      (∑ i : {i : σ // block i = j}, base c i.val) +
      (∑ i : {i : Free c // block i.val = j}, x i.val) := by
  classical
  simp only [expand, Finset.sum_add_distrib]
  apply congrArg (fun n => (∑ i : {i : σ // block i = j}, base c i.val) + n)
  let s := Finset.univ.filter (fun i : {i : σ // block i = j} => (c i.val).val = M)
  calc
    _ = ∑ i ∈ s, if h : (c i.val).val = M then x ⟨i.val, h⟩ else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi h
      exact dif_neg (fun he => h (Finset.mem_filter.mpr ⟨hi, he⟩))
    _ = _ := by
      refine Finset.sum_bij
        (fun i hi => (⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, i.prop⟩ :
          {i : Free c // block i.val = j})) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_univ _
      · intro i hi k hk h
        exact Subtype.ext
          (congrArg (fun z : {i : Free c // block i.val = j} => z.val.val) h)
      · intro i _
        refine ⟨⟨i.val.val, i.prop⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, i.val.prop⟩, ?_⟩
        rfl
      · intro i hi
        exact dif_pos (Finset.mem_filter.mp hi).2

end Q476.GeomCells
