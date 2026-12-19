import TestPower60Ramify

/-! Diagonal powers of affine space. A power in just one coordinate is the
actual pullback of the corresponding line map, even over the branch locus. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m : ℕ}

abbrev vec (α : Type) := 𝔸(α; base)
abbrev π (α : Type) : vec α ⟶ base := vec α ↘ base
abbrev pr (i : α) : vec α ⟶ line := reindex (fun _ : Unit ↦ i) base

def diagonal (e : α → ℕ) : vec α ⟶ vec α :=
  homOfVector (π α) (fun i ↦ coord base i ^ e i)

lemma diagonal_over (e : α → ℕ) : diagonal e ≫ π α = π α := homOfVector_over ..

lemma diagonal_coord (e : α → ℕ) (i : α) :
    (diagonal e).appTop (coord base i) = coord base i ^ e i := homOfVector_appTop_coord ..

lemma diagonal_one : diagonal (fun _ : α ↦ 1) = 𝟙 (vec α) := by
  apply AffineSpace.hom_ext
  · rw [Category.id_comp, diagonal_over]
  · intro i
    rw [diagonal_coord, pow_one]; rfl

lemma diagonal_mul (e d : α → ℕ) :
    diagonal (fun i ↦ e i * d i) = diagonal e ≫ diagonal d := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, diagonal_over, diagonal_over, diagonal_over]
  · intro i
    rw [Scheme.Hom.comp_appTop_apply, diagonal_coord, diagonal_coord, map_pow,
      diagonal_coord, pow_mul]

lemma pr_over (i : α) : pr i ≫ proj = π α := reindex_over ..

lemma pr_coord (i : α) (j : Unit) : (pr i).appTop (coord base j) = coord base i :=
  reindex_appTop_coord ..

lemma pr_ideal (i : α) (j : Unit) : (coordIdeal base j).comap (pr i) = coordIdeal base i := by
  have h := (hasGenerator_coordIdeal base j).comap (pr i)
  rw [pr_coord] at h
  exact ext_stalk fun x ↦ (h x).trans (hasGenerator_coordIdeal base i x).symm

section
variable [DecidableEq α]

def step (i : α) (m : ℕ) : vec α ⟶ vec α :=
  diagonal (fun j ↦ if j = i then m else 1)

lemma step_over (i : α) (m : ℕ) : step i m ≫ π α = π α := diagonal_over _

lemma step_here (i : α) (m : ℕ) : (step i m).appTop (coord base i) = coord base i ^ m := by
  rw [step, diagonal_coord, ite_eq_left rfl]

lemma step_else {i j : α} (m : ℕ) (hne : j ≠ i) :
    (step i m).appTop (coord base j) = coord base j := by
  rw [step, diagonal_coord, ite_eq_right hne, pow_one]

lemma step_ideal {i j : α} (m : ℕ) (hne : j ≠ i) :
    (coordIdeal base j).comap (step i m) = coordIdeal base j := by
  have h := (hasGenerator_coordIdeal base j).comap (step i m)
  rw [step_else m hne] at h
  exact ext_stalk fun x ↦ (h x).trans (hasGenerator_coordIdeal base j x).symm

/-- On a test scheme, keep all but the chosen coordinate and insert the given root. -/
theorem step_square (i : α) (m : ℕ) : IsPullback (step i m) (pr i) (pr i) (power m) := by
  apply IsPullback.mk'
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, pr_over, step_over, Category.assoc, power, homOfVector_over, pr_over]
    · intro j
      rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply, pr_coord,
        step_here, power, homOfVector_appTop_coord, map_pow, pr_coord]
  · intro T a b h₁ h₂
    apply AffineSpace.hom_ext
    · simpa only [Category.assoc, step_over] using
        congrArg (fun u : T ⟶ vec α ↦ u ≫ π α) h₁
    · intro j
      by_cases hj : j = i
      · subst j
        simpa only [Scheme.Hom.comp_appTop_apply, pr_coord] using
          congrArg (fun u : T ⟶ line ↦ u.appTop (coord base ())) h₂
      · simpa only [Scheme.Hom.comp_appTop_apply, step_else m hj] using
          congrArg (fun u : T ⟶ vec α ↦ u.appTop (coord base j)) h₁
  · intro T a b h
    let z : α → Γ(T, ⊤) := fun j ↦
      if j = i then b.appTop (coord base ()) else a.appTop (coord base j)
    refine ⟨homOfVector (a ≫ π α) z, ?_, ?_⟩
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, step_over, homOfVector_over]
      · intro j
        rw [Scheme.Hom.comp_appTop_apply]
        by_cases hj : j = i
        · subst j
          rw [step_here, map_pow, homOfVector_appTop_coord, show z i = _ from ite_eq_left rfl]
          simpa only [Scheme.Hom.comp_appTop_apply, pr_coord, power, homOfVector_appTop_coord,
            map_pow] using congrArg (fun u : T ⟶ line ↦ u.appTop (coord base ())) h.symm
        · rw [step_else m hj, homOfVector_appTop_coord]
          exact ite_eq_right hj
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, pr_over, homOfVector_over]
        simpa only [Category.assoc, pr_over, power, homOfVector_over] using
          congrArg (fun u : T ⟶ line ↦ u ≫ proj) h
      · intro j
        rw [Scheme.Hom.comp_appTop_apply, pr_coord, homOfVector_appTop_coord]
        exact ite_eq_left rfl
end

/-- Isolate a chosen label; this also works if the other labels have empty support. -/
def splitLabel (i : ι) : (Unit ⊕ {j : ι // j ≠ i}) ≃ ι :=
  Equiv.ofBijective (Sum.elim (fun _ : Unit ↦ i) Subtype.val) (by
    refine ⟨Sum.elim_injective.mpr ⟨Function.injective_of_subsingleton _,
      Subtype.val_injective, fun _ j ↦ j.property.symm⟩, fun j ↦ ?_⟩
    by_cases h : j = i
    · exact ⟨Sum.inl (), h.symm⟩
    · exact ⟨Sum.inr ⟨j,h⟩, rfl⟩)

lemma replace_label {a : X ⟶ line} {p : Y ⟶ X} {q : Y ⟶ line}
    {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData}
    (hm : 0 < m) (sq : IsPullback p q a (power m)) (h : (a ≫ proj).SNC D)
    (i : ι) (hD : D i = (coordIdeal base ()).comap a)
    (hE : E i = (coordIdeal base ()).comap q) (hrest : ∀ j, j ≠ i → E j = (D j).comap p) :
    (p ≫ a ≫ proj).SNC E := by
  let D' : {j : ι // j ≠ i} → X.IdealSheafData := fun j ↦ D j.val
  have h₁ : D ∘ splitLabel i = Sum.elim (fun j : Unit ↦ (coordIdeal base j).comap a) D' := by
    funext j; cases j with
    | inl => exact hD
    | inr => rfl
  have h₂ : E ∘ splitLabel i = Sum.elim (fun j : Unit ↦ (coordIdeal base j).comap q)
      (fun k ↦ (D' k).comap p) := by
    funext j; cases j with
    | inl => exact hE
    | inr j => exact hrest _ j.property
  have hd := h.restrict (splitLabel i).injective
  rw [h₁] at hd
  have he := snc_one hm sq hd
  rw [← h₂] at he
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    he.restrict (splitLabel i).symm.injective

/-- All labelled coordinate hypersurfaces together with a secondary family. -/
def boundary (a : X ⟶ vec α) (D : ι → X.IdealSheafData) : α ⊕ ι → X.IdealSheafData :=
  Sum.elim (fun i ↦ (coordIdeal base i).comap a) D

lemma snc_step [DecidableEq α] {i : α} {a : X ⟶ vec α} {p : Y ⟶ X} {q : Y ⟶ vec α}
    {D : ι → X.IdealSheafData} (hm : 0 < m) (sq : IsPullback p q a (step i m))
    (h : (a ≫ π α).SNC (boundary a D)) :
    (q ≫ π α).SNC (boundary q (fun k ↦ (D k).comap p)) := by
  have sq' := sq.paste_vert (step_square i m)
  have he : p ≫ (a ≫ pr i) ≫ proj = q ≫ π α := by
    rw [Category.assoc, pr_over, ← Category.assoc, sq.w, Category.assoc, step_over]
  rw [← he]
  apply replace_label (D := boundary a D) hm sq' _ (Sum.inl i)
  · rw [comap_comp, pr_ideal]; rfl
  · rw [comap_comp, pr_ideal]; rfl
  · rintro (j|k) hne
    · have hj : j ≠ i := fun e ↦ hne (congrArg Sum.inl e)
      change (coordIdeal base j).comap q = ((coordIdeal base j).comap a).comap p
      rw [← comap_comp, sq.w, comap_comp, step_ideal m hj]
    · rfl
  · rw [Category.assoc, pr_over]; exact h

section
variable [DecidableEq α]

def exps (e : α → ℕ) (s : Finset α) (j : α) := if j ∈ s then e j else 1

lemma diagonal_insert (e : α → ℕ) {s : Finset α} {i : α} (hi : i ∉ s) :
    diagonal (exps e (insert i s)) = step i (e i) ≫ diagonal (exps e s) := by
  rw [step, ← diagonal_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp [exps, hi]
  · simp [exps, hj]

/-- Induct on the set of coordinates actually powered. The intermediate scheme
is the canonical pullback for the smaller set. -/
lemma snc_finset (e : α → ℕ) (he : ∀ i, 0 < e i) (s : Finset α)
    {a : X ⟶ vec α} {p : Y ⟶ X} {q : Y ⟶ vec α} {D : ι → X.IdealSheafData}
    (sq : IsPullback p q a (diagonal (exps e s))) (h : (a ≫ π α).SNC (boundary a D)) :
    (q ≫ π α).SNC (boundary q (fun k ↦ (D k).comap p)) := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have heq : exps e ∅ = fun _ ↦ 1 := by funext i; simp [exps]
    rw [heq, diagonal_one] at sq
    have := sq.isIso_fst_of_isIso
    have hw : p ≫ a = q := sq.w.trans (Category.comp_id q)
    have hq := h.precomp p
    rw [← Category.assoc, hw] at hq
    refine (show (fun j ↦ (boundary a D j).comap p) =
        boundary q (fun k ↦ (D k).comap p) from ?_) ▸ hq
    funext j
    cases j with
    | inl i => exact ((coordIdeal base i).comap_comp p a).symm.trans (by rw [hw]; rfl)
    | inr k => rfl
  | @insert i s hi ih =>
    rw [diagonal_insert e hi] at sq
    have t := IsPullback.of_hasPullback a (diagonal (exps e s))
    have h₁ := ih t
    have h₂ := snc_step (he i) (sq.of_right' t) h₁
    simpa only [← comap_comp, IsPullback.lift_fst] using h₂
end

/-- Simultaneous roots with possibly different positive exponents. -/
theorem snc_diagonal [Finite α] {e : α → ℕ} {a : X ⟶ vec α}
    {p : Y ⟶ X} {q : Y ⟶ vec α} {D : ι → X.IdealSheafData}
    (he : ∀ i, 0 < e i) (sq : IsPullback p q a (diagonal e))
    (h : (a ≫ π α).SNC (boundary a D)) :
    (q ≫ π α).SNC (boundary q (fun k ↦ (D k).comap p)) := by
  classical
  let := Fintype.ofFinite α
  apply snc_finset e he Finset.univ _ h
  rw [show exps e Finset.univ = e by funext i; simp [exps]]
  exact sq

#print axioms step_square
#print axioms replace_label
#print axioms snc_step
#print axioms snc_diagonal
end Q478.Power60.Ramify
