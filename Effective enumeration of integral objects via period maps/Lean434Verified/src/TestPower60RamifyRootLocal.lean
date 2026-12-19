import TestPower60RamifyRoot

/-! Split the power cover at a point. Powers of units give an étale factor;
the remaining square is a base change from just the active axes. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y T : Scheme.{0}} {α β : Type} {m : ℕ}

/-- Take powers only on the indicated subset of the coordinates. -/
def mask (P : α → Prop) [DecidablePred P] (m : ℕ) (i : α) := if P i then m else 1

abbrev axes (P : α → Prop) := reindex (@Subtype.val α P) base

lemma axes_square (P : α → Prop) [DecidablePred P] (m : ℕ) :
    IsPullback (diagonal (mask P m)) (axes P) (axes P) (diagonal (fun _ ↦ m)) := by
  apply IsPullback.mk'
  · apply AffineSpace.hom_ext
    · simp only [Category.assoc, axes, reindex_over, diagonal_over, π]
    · intro j
      simp only [Scheme.Hom.comp_appTop_apply, axes, reindex_appTop_coord, diagonal_coord,
        map_pow, mask, ite_eq_left j.property]
  · intro Z a b h₁ h₂
    apply AffineSpace.hom_ext
    · simpa only [Category.assoc, diagonal_over] using
        congrArg (fun u : Z ⟶ vec α ↦ u ≫ π α) h₁
    · intro j
      by_cases hj : P j
      · simpa only [Scheme.Hom.comp_appTop_apply, axes, reindex_appTop_coord] using
          congrArg (fun u : Z ⟶ vec (Subtype P) ↦ u.appTop (coord base ⟨j,hj⟩)) h₂
      · simpa only [Scheme.Hom.comp_appTop_apply, diagonal_coord, mask, ite_eq_right hj, pow_one] using
          congrArg (fun u : Z ⟶ vec α ↦ u.appTop (coord base j)) h₁
  · intro Z a b h
    let z : α → Γ(Z, ⊤) := fun j ↦
      if hj : P j then b.appTop (coord base ⟨j,hj⟩) else a.appTop (coord base j)
    refine ⟨homOfVector (a ≫ π α) z, ?_, ?_⟩
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, diagonal_over, homOfVector_over]
      · intro j
        rw [Scheme.Hom.comp_appTop_apply, diagonal_coord, map_pow, homOfVector_appTop_coord]
        by_cases hj : P j
        · simpa only [Scheme.Hom.comp_appTop_apply, axes, reindex_appTop_coord, diagonal_coord,
            map_pow, z, mask, ite_eq_left hj, dite_eq_left hj] using
            congrArg (fun u : Z ⟶ vec (Subtype P) ↦ u.appTop (coord base ⟨j,hj⟩)) h.symm
        · simp only [z, mask, ite_eq_right hj, dite_eq_right hj, pow_one]
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, axes, reindex_over, homOfVector_over]
        simpa only [Category.assoc, axes, reindex_over, diagonal_over] using
          congrArg (fun u : Z ⟶ vec (Subtype P) ↦ u ≫ π _) h
      · intro j
        rw [Scheme.Hom.comp_appTop_apply, axes, reindex_appTop_coord, homOfVector_appTop_coord]
        exact dite_eq_left j.property

lemma diagonal_etale [Finite α] (e : α → ℕ) (x : vec α)
    (h : ∀ i, IsUnit ((e i : (vec α).Os x) * raw base i x ^ (e i - 1))) :
    (diagonal e).EtaleAt x := by
  apply (AffineSpace.chart_iff_homOfVector (π α) x _).mp
  simp only [map_pow, ← AffineSpace.raw_apply]
  have c := AffineSpace.chart x
  apply Scheme.Hom.Coord.chart _ c.rdim_eq.le
  refine ⟨c.fpAt, (RingHom.formalCoord_iff_surjective_evalPi c.coord.smoothAt.formal
    c.fpAt.essFiniteType (RingHom.id ((vec α).Os x))).mpr ?_⟩
  intro b
  choose d hd using fun i ↦ (h i).exists_right_inv
  obtain ⟨v,hv⟩ := c.coord.formal.surjective_evalPi (RingHom.id ((vec α).Os x)) (fun i ↦ d i * b i)
  refine ⟨v, funext fun i ↦ ?_⟩
  have hv' : v (raw base i x) = d i * b i := congrFun hv i
  rw [RingHom.Tangent.evalPi_apply, RingHom.Tangent.apply_pow, RingHom.id_apply,
    hv', ← mul_assoc, hd, one_mul]

lemma cast_unit {g : X ⟶ base} (hm : 0 < m) (x : X) : IsUnit (m : X.Os x) := by
  have hn : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
  simpa only [map_natCast] using hn.map (g.pt (X.ptOs x)).toRingHom

lemma chart_over [Finite α] {p : Y ⟶ X} {a : X ⟶ vec α} {q : Y ⟶ vec α}
    {l : Y ⟶ T} {p₀ : T ⟶ X} {q₀ : T ⟶ vec α} {f : X ⟶ base} {y : Y}
    {r : β → X.Os (p y)} (ha : a ≫ π α = f)
    (h : f.Chart (p y) (Sum.elim (fun i ↦ a.rawMap (raw base i) (p y)) r))
    (sq : IsPullback p₀ q₀ a (diagonal (fun _ ↦ m))) (hl : l.EtaleAt y)
    (hp : l ≫ p₀ = p) (hq : l ≫ q₀ = q) :
    (p ≫ f).Chart y (Sum.elim (fun i ↦ q.rawMap (raw base i) y) (p.mapOs y ∘ r)) := by
  subst p q f
  have hr : a.Chart (p₀ (l y)) r := h.of_comp (AffineSpace.chart _)
  have ht := (Scheme.Hom.Chart.baseChange (x' := l y) sq hr).comp (AffineSpace.chart _)
  have hw : p₀ ≫ a ≫ π α = q₀ ≫ π α := by
    rw [← Category.assoc, sq.w, Category.assoc, diagonal_over]
  rw [Category.assoc, hw, Scheme.Hom.comp_mapOs]
  convert ht.precomp hl using 1
  funext j; cases j <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply, Scheme.Hom.rawMap_apply]; rfl

/-- The étale factor is retained, not discarded on the branch locus. -/
theorem masked_chart [Finite α] {p : Y ⟶ X} {a : X ⟶ vec α} {q : Y ⟶ vec α}
    {f : X ⟶ base} {y : Y} {r : β → X.Os (p y)} (P : α → Prop)
    (hm : 0 < m) (ha : a ≫ π α = f) (sq : IsPullback p q a (diagonal (fun _ ↦ m)))
    (hu : ∀ i, ¬ P i → IsUnit (raw base i (q y)))
    (h : f.Chart (p y) (Sum.elim (fun i : Subtype P ↦ a.rawMap (raw base i.val) (p y)) r)) :
    (p ≫ f).Chart y (Sum.elim (fun i : Subtype P ↦ q.rawMap (raw base i.val) y) (p.mapOs y ∘ r)) := by
  classical
  let C := fun i ↦ ¬ P i
  have e : (fun _ : α ↦ m) = fun i ↦ mask C m i * mask P m i := by
    funext i; by_cases hi : P i <;> simp [mask,C,hi]
  rw [e, diagonal_mul] at sq
  have t := IsPullback.of_hasPullback a (diagonal (mask P m))
  have b := sq.of_right' t
  have het : (diagonal (mask C m)).EtaleAt (q y) := by
    apply diagonal_etale
    intro i
    by_cases hi : P i
    · simp [mask, C, hi]
    · simp only [mask, C, ite_eq_left hi]
      exact (cast_unit (g := π α) hm _).mul ((hu i hi).pow _)
  have hl := Scheme.Hom.EtaleAt.baseChange (x' := y) b.flip het
  have hw : (a ≫ axes P) ≫ π _ = f := by rw [Category.assoc, axes, reindex_over]; exact ha
  have hq : q ≫ diagonal (mask C m) ≫ axes P = q ≫ axes P := by
    congr 1
    apply AffineSpace.hom_ext
    · rw [Category.assoc, axes, reindex_over, diagonal_over]
    · intro j
      simp only [Scheme.Hom.comp_appTop_apply, axes, reindex_appTop_coord, diagonal_coord,
        mask, C, j.property, not_true_eq_false, ite_false, pow_one]
  have hc := chart_over (r := r) (p := p) hw (by simpa only [Scheme.Hom.comp_rawMap,
    RingHom.comp_apply, axes, rawMap_reindex] using h) (t.paste_vert (axes_square P m)) hl
      (by rw [IsPullback.lift_fst]) (q := q ≫ axes P)
      (by rw [← Category.assoc, IsPullback.lift_snd, Category.assoc, hq])
  simpa only [Scheme.Hom.comp_rawMap, RingHom.comp_apply, axes, rawMap_reindex] using hc

#print axioms masked_chart
end Q478.Power60.Ramify
