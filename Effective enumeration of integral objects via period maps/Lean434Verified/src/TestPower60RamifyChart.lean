import TestPower60RamifyCover
import TestPower60Fermat

/-! On a standard open, the pullback of the projective coordinate power map
(over ℤ) is the actual affine power square over ℂ. The comparison is by the
universal property on all test schemes, not just on complex points. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m : ℕ} {i : α}
    {a : X ⟶ PSpace α} {p : Y ⟶ X} {q : Y ⟶ PSpace α}

/-- The affine coordinates on a chart of projective space, pulled back to `X`. -/
def ratios (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i) (j : {j : α // j ≠ i}) : Γ(X, ⊤) :=
  a.appLE _ ⊤ ha (PSpace.ratio i j)

lemma ratios_comp (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i) (p : Y ⟶ X) (j : {j : α // j ≠ i}) :
    p.appTop (ratios ha j) = ratios (a := p ≫ a) (fun _ _ ↦ ha trivial) j :=
  Scheme.Hom.appLE_appTop_apply ..

lemma chart_preimage (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (sq : IsPullback p q a (Fermat.power α m)) : ⊤ ≤ q ⁻¹ᵁ PSpace.chart i := by
  rw [← Fermat.preimage hm i]
  change ⊤ ≤ (q ≫ Fermat.power α m) ⁻¹ᵁ PSpace.chart i
  rw [← sq.w]
  exact fun _ _ ↦ ha trivial

lemma ratios_power (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (ha' : ⊤ ≤ (a ≫ Fermat.power α m) ⁻¹ᵁ PSpace.chart i) (j : {j : α // j ≠ i}) :
    ratios ha' j = ratios ha j ^ m := by
  have e := ConcreteCategory.congr_hom (a.appLE_comp_appLE (Fermat.power α m)
    (PSpace.chart i) (PSpace.chart i) ⊤ (Fermat.preimage hm i).ge ha) (PSpace.ratio i j)
  rw [CommRingCat.comp_apply, Fermat.app_ratio hm, map_pow] at e
  exact e.symm

/-- No choice of chart isomorphism, and no flatness or smoothness hypothesis. -/
theorem chart_square (f : X ⟶ base) (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (sq : IsPullback p q a (Fermat.power α m)) :
    IsPullback p (homOfVector (p ≫ f) (ratios (chart_preimage hm ha sq)))
      (homOfVector f (ratios ha)) (diagonal (fun _ ↦ m)) := by
  let hq := chart_preimage hm ha sq
  apply IsPullback.mk'
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, homOfVector_over, Category.assoc, diagonal_over, homOfVector_over]
    · intro j
      rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply,
        diagonal_coord, map_pow, homOfVector_appTop_coord, homOfVector_appTop_coord,
        ratios_comp]
      exact (Scheme.Hom.appLE_congr_hom_apply sq.w _ (PSpace.ratio i j)).trans
        (ratios_power hm hq _ j)
  · intro T r s hp hb
    apply sq.hom_ext hp
    apply PSpace.hom_ext_chart i (f := r ≫ q) (g := s ≫ q)
      (fun _ _ ↦ hq trivial) (fun _ _ ↦ hq trivial)
    intro j hj
    have e := congrArg (fun u : T ⟶ vec {j : α // j ≠ i} ↦ u.appTop (coord base ⟨j,hj⟩)) hb
    simp only [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord, ratios_comp] at e
    exact e
  · intro T r b h
    obtain ⟨c,hc,ec⟩ := PSpace.exists_hom_chart i (fun j ↦ b.appTop (coord base j))
    have hc' : ⊤ ≤ (c ≫ Fermat.power α m) ⁻¹ᵁ PSpace.chart i := by
      change ⊤ ≤ c ⁻¹ᵁ (Fermat.power α m ⁻¹ᵁ PSpace.chart i)
      rw [Fermat.preimage hm i]
      exact hc
    have w : r ≫ a = c ≫ Fermat.power α m := by
      apply PSpace.hom_ext_chart i (f := r ≫ a) (fun _ _ ↦ ha trivial) hc'
      intro j hj
      let k : {j : α // j ≠ i} := ⟨j, hj⟩
      have e := congrArg (fun u : T ⟶ vec {j : α // j ≠ i} ↦ u.appTop (coord base k)) h
      simp only [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord, diagonal_coord,
        map_pow, ratios_comp] at e
      exact e.trans ((congrArg (fun z : Γ(T, ⊤) ↦ z ^ m) (ec k).symm).trans
        (ratios_power hm hc hc' k).symm)
    refine ⟨sq.lift r c w, sq.lift_fst _ _ _, ?_⟩
    apply AffineSpace.hom_ext
    · rw [Category.assoc, homOfVector_over, ← Category.assoc, IsPullback.lift_fst]
      simpa only [Category.assoc, homOfVector_over, diagonal_over] using
        congrArg (fun u : T ⟶ vec {j : α // j ≠ i} ↦ u ≫ π _) h
    · intro j
      rw [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord, ratios_comp]
      exact (Scheme.Hom.appLE_congr_hom_apply (sq.lift_snd r c w) _ (PSpace.ratio i j)).trans (ec j)

/-- Consume the projective power pullback on the whole chosen chart. -/
theorem on_chart [Finite α] {f : X ⟶ base} (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (sq : IsPullback p q a (Fermat.power α m))
    {I : {j : α // j ≠ i} → X.IdealSheafData} {D : ι → X.IdealSheafData}
    (ht : ∀ j, (I j).HasGenerator (ratios ha j)) (h : f.SNC (Sum.elim I D)) :
    RootData f (ratios ha) (fun _ ↦ m) I D p
      (homOfVector (p ≫ f) (ratios (chart_preimage hm ha sq))) :=
  simultaneous (fun _ ↦ hm) ht h (chart_square f hm ha sq)

#print axioms chart_square
#print axioms on_chart
end Q478.Power60.Ramify
