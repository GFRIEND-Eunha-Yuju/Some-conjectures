import DengCurvePeriod
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Transcendence.Geo.An.SmoothUniversal
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! A surjection to the projective line of pullback degree one is an isomorphism.
Count zeros of a linear form through each complex point, then use properness
and the characteristic-zero smooth-target criterion on geometric points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry.Numerical
open Positive.Active.CurvePeriod

namespace GenusDegree40
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 5000

private theorem line_smooth : Smooth projectiveLine.π := by
  change Smooth (prod.fst : Sp ℂ ⨯ PSpace (Fin 2) ⟶ Sp ℂ)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (PSpace.relChart _) (PSpace.iSup_relChart _)
  intro i
  rw [← PSpace.relChartIso_hom_over]
  infer_instance

variable {Y : SchFT ℂ}

/-- A nonzero section of degree one cannot vanish at two different points. -/
private theorem unique_zero [IsIntegral Y.X] [IsProjective Y.π]
    (hd : topologicalKrullDim Y.X = 1) {L : Y.X.Line} (hdeg : degree L = 1)
    {s : Y.X.Raw} (hs : L.Reg s) (hn : s ≠ 0) {x y : Y.X}
    (hx : ¬ IsUnit (s x)) (hy : ¬ IsUnit (s y)) : x = y := by
  classical
  have hf := finiteZeros Y.π hd.le hs hn
  let w (z : Y.X) := (vanishing s z).toNat
  have hw (z : Y.X) (hz : ¬ IsUnit (s z)) : 0 < w z :=
    ENat.toNat_pos (mt (vanishing_eq_zero z).mp hz) (hf.length z).ne
  have hsum : (∑ᶠ z, w z) = 1 := by
    rw [degree_eq_zeros Y.π hd hs hn] at hdeg
    exact_mod_cast (show ((∑ᶠ z, w z : ℕ) : ℤ) = 1 from hdeg)
  have hfin : (Function.support w).Finite := hf.finite.subset fun z hz h ↦
    hz (congrArg ENat.toNat h)
  by_contra hne
  have hx' := hw x hx
  have hy' := hw y hy
  have hsub : ({x, y} : Finset Y.X) ⊆ hfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx'.ne'
    · rw [Finset.mem_singleton.mp hz]; exact hy'.ne'
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ ↦ Nat.zero_le (w z))
  rw [finsum_eq_sum_of_support_subset _ (by simp : Function.support w ⊆
    (hfin.toFinset : Set Y.X))] at hsum
  rw [Finset.sum_pair hne, hsum] at hle
  omega

/-- The equation `Xⱼ - c Xᵢ` through `p` does not vanish identically after
pullback: the opposite coordinate centre has a preimage by surjectivity. -/
private theorem through_point (f : Y ⟶ projectiveLine) [Surjective f.hom]
    (p : projectiveLine.ratPt) :
    ∃ s : projectiveLine.X.Raw, (PSpace.relO1 (Sp ℂ) (Fin 2)).Reg s ∧
      f.hom.rawMap s ≠ 0 ∧ ¬ IsUnit (s p.val.support) := by
  let X : Fin 2 → projectiveLine.X.Raw := PSpace.relX (Sp ℂ)
  obtain ⟨i, hi⟩ := (PSpace.generates_relX (Sp ℂ) (Fin 2)).exists_isUnit p.val.support
  let j := i.rev
  let c := p.val.eval (X j) / p.val.eval (X i)
  let s := X j - projectiveLine.π.spCoord c * X i
  refine ⟨s, (PSpace.reg_relX _ j).sub ((PSpace.reg_relX _ i).left_mul
    (fun z ↦ (projectiveLine.π.regAt_spCoord c z).to𝒪)), ?_, ?_⟩
  · let a : Sp ℂ := default
    let b := ProjectiveLine.center (Sp ℂ) j a
    obtain ⟨z,hz⟩ := f.hom.surjective b
    have hj : IsUnit (X j b) := (PSpace.isUnit_relX _ j _).mpr
      ((ProjectiveLine.lands_center _ j).mem a)
    have hi' : ¬ IsUnit (X i b) := by
      have hb : b ∈ Set.range (ProjectiveLine.center (Sp ℂ) j) := ⟨a,rfl⟩
      rw [ProjectiveLine.range_center _ (ProjectiveLine.rev_ne i)] at hb
      exact fun hu ↦ hb ((PSpace.isUnit_relX _ i _).mp hu)
    intro he
    have he' : f.hom.mapOs z (X j (f.hom z)) =
        f.hom.mapOs z (projectiveLine.π.spCoord c (f.hom z) * X i (f.hom z)) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact congrFun he z
    rw [← hz] at hi' hj
    apply hi' ∘ (isUnit_map_iff (f.hom.mapOs z) _).mp
    rw [map_mul] at he'
    exact isUnit_of_mul_isUnit_right (he' ▸ hj.map (f.hom.mapOs z))
  · have hn : p.val.eval (X i) ≠ 0 := (hi.map p.val.evalOs).ne_zero
    have he : p.val.eval s = 0 := by
      rw [show s = X j - projectiveLine.π.spCoord c * X i from rfl, map_sub, map_mul,
        Scheme.Hom.eval_spCoord, p.property, Sp.toRingHom_pt, RingHom.id_apply]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
    exact fun hu ↦ (hu.map p.val.evalOs).ne_zero he

/-- The degree-one map itself, not merely the source curve, is an isomorphism. -/
theorem isIso_of_degree_one [IsIntegral Y.X] [IsProjective Y.π]
    (hd : topologicalKrullDim Y.X = 1) (f : Y ⟶ projectiveLine) [Surjective f.hom]
    (hdeg : degree (f.hom.lineMap (PSpace.relO1 (Sp ℂ) (Fin 2))) = 1) : IsIso f := by
  have hinj : Function.Injective (f.pt : Y.ratPt → projectiveLine.ratPt) := by
    intro x y hxy
    obtain ⟨s,hs,hn,hx⟩ := through_point f (f.pt x)
    have hy : ¬ IsUnit (s (f.pt y).val.support) := hxy ▸ hx
    apply Y.support_injective
    apply unique_zero (Y := Y) hd hdeg (hs.pull f.hom) hn
    · exact fun hu ↦ hx ((isUnit_map_iff (f.hom.mapOs x.val.support) _).mp hu)
    · exact fun hu ↦ hy ((isUnit_map_iff (f.hom.mapOs y.val.support) _).mp hu)
  have := line_smooth
  have := IsProjective.isProper Y.π
  have : IsProper (f.hom ≫ projectiveLine.π) := by rw [f.over]; infer_instance
  have := IsProper.of_comp f.hom projectiveLine.π
  have : IsIso f.hom := by
    apply Scheme.Hom.iso_of_geom_bijective_proper projectiveLine.π f.hom (Sp.pt (RingHom.id ℂ))
    · rw [f.over]
      exact fun x y h ↦ hinj (Subtype.ext h)
    · intro y
      obtain ⟨x,hx⟩ := (f.ratPt_mem_range y).mpr (f.hom.surjective y.val.support)
      exact ⟨x.val,congrArg Subtype.val hx⟩
  exact SFT.isIso_of_hom f

theorem nonempty_iso_of_degree_one [IsIntegral Y.X] [IsProjective Y.π]
    (hd : topologicalKrullDim Y.X = 1) (f : Y ⟶ projectiveLine) [Surjective f.hom]
    (hdeg : degree (f.hom.lineMap (PSpace.relO1 (Sp ℂ) (Fin 2))) = 1) :
    Nonempty (Y ≅ projectiveLine) := by
  have := isIso_of_degree_one hd f hdeg
  exact ⟨asIso f⟩

end GenusDegree40
