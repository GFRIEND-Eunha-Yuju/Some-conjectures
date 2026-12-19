import TestPower60RamifyVector

/-! Global equations for the cartesian power cover. The labels downstairs
may be arbitrary ideal sheaves with the stated global generators. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m : ℕ}
    {f : X ⟶ base} {t : α → Γ(X, ⊤)} {e : α → ℕ}
    {I : α → X.IdealSheafData} {D : ι → X.IdealSheafData}
    {p : Y ⟶ X} {q : Y ⟶ vec α}

/-- The actual root functions and their reduced coordinate ideals. -/
def roots (q : Y ⟶ vec α) (i : α) : Γ(Y, ⊤) := q.appTop (coord base i)

def divisors (q : Y ⟶ vec α) (i : α) : Y.IdealSheafData := (coordIdeal base i).comap q

lemma generator (q : Y ⟶ vec α) (i : α) : (divisors q i).HasGenerator (roots q i) :=
  (hasGenerator_coordIdeal base i).comap q

lemma equations (sq : IsPullback p q (homOfVector f t) (diagonal e)) (i : α) :
    p.appTop (t i) = roots q i ^ e i := by
  have h := congrArg (fun b : Y ⟶ vec α ↦ b.appTop (coord base i)) sq.w
  simpa only [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord, diagonal_coord,
    map_pow, roots] using h

lemma over (sq : IsPullback p q (homOfVector f t) (diagonal e)) : p ≫ f = q ≫ π α := by
  rw [← homOfVector_over f t, ← Category.assoc, sq.w, Category.assoc, diagonal_over]

lemma multiplicity (ht : ∀ i, (I i).HasGenerator (t i))
    (sq : IsPullback p q (homOfVector f t) (diagonal e)) (i : α) :
    (I i).comap p = (divisors q i) ^ e i := by
  apply ext_stalk
  intro y
  rw [((ht i).comap p) y, equations sq i, map_pow, stalk_pow,
    generator q i y, Ideal.span_singleton_pow]

/-- Exact output contract, including the distinction between the pulled-back
ideal and the ideal of the new root label. -/
structure RootData (f : X ⟶ base) (t : α → Γ(X, ⊤)) (e : α → ℕ)
    (I : α → X.IdealSheafData) (D : ι → X.IdealSheafData) (p : Y ⟶ X) (q : Y ⟶ vec α) : Prop where
  eqn (i : α) : p.appTop (t i) = roots q i ^ e i
  gen (i : α) : (divisors q i).HasGenerator (roots q i)
  mult (i : α) : (I i).comap p = (divisors q i) ^ e i
  smooth : Smooth (p ≫ f)
  snc : (p ≫ f).SNC (Sum.elim (divisors q) (fun k ↦ (D k).comap p))

/-- Finite simultaneous extraction, allowing positive unequal orders. -/
theorem simultaneous [Finite α] (he : ∀ i, 0 < e i) (ht : ∀ i, (I i).HasGenerator (t i))
    (h : f.SNC (Sum.elim I D)) (sq : IsPullback p q (homOfVector f t) (diagonal e)) :
    RootData f t e I D p q := by
  have hI : (fun i ↦ (coordIdeal base i).comap (homOfVector f t)) = I :=
    funext fun i ↦ ideal_of_section f t i (ht i)
  have hs := snc_diagonal (D := D) he sq (by
    rw [π, homOfVector_over, boundary, hI]; exact h)
  rw [← over sq] at hs
  exact ⟨equations sq, generator q, multiplicity ht sq, hs.smooth, hs⟩

/-- The usual constant-order pullback, with no hypotheses on its source. -/
theorem simultaneous_pullback [Finite α] (hm : 0 < m) (ht : ∀ i, (I i).HasGenerator (t i))
    (h : f.SNC (Sum.elim I D)) :
    let a := homOfVector f t
    let b := diagonal (fun _ : α ↦ m)
    RootData f t (fun _ ↦ m) I D (pullback.fst a b) (pullback.snd a b) :=
  simultaneous (fun _ ↦ hm) ht h (IsPullback.of_hasPullback _ _)

/-- On an affine base this is an affine chart with precisely the pushout
of section rings, in particular for α = Unit. -/
theorem affine_chart [IsAffine X] (sq : IsPullback p q (homOfVector f t) (diagonal e)) :
    IsAffine Y ∧ IsPushout (homOfVector f t).appTop (diagonal e).appTop p.appTop q.appTop :=
  ⟨IsAffine.of_isPullback sq, isPushout_appTop_of_isPullback sq⟩

/-- The affine morphism is quasi-compact. Together with smoothness this keeps
the structural morphism of finite type when the original one is. -/
theorem finite_type [Finite α] [QuasiCompact f] (he : ∀ i, 0 < e i)
    (ht : ∀ i, (I i).HasGenerator (t i)) (h : f.SNC (Sum.elim I D))
    (sq : IsPullback p q (homOfVector f t) (diagonal e)) :
    LocallyOfFiniteType (p ≫ f) ∧ QuasiCompact (p ≫ f) := by
  have := (simultaneous he ht h sq).smooth
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  exact ⟨inferInstance, inferInstance⟩

#print axioms equations
#print axioms multiplicity
#print axioms simultaneous
#print axioms simultaneous_pullback
#print axioms affine_chart
#print axioms finite_type
end Q478.Power60.Ramify
