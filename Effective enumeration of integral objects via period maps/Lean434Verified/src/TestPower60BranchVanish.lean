import TestPower60BranchIterate
import TestPower60TorsionWedge
import TestPower60FieldTracePoleDescent

/-! # The fractional branch vanishing theorem

A surviving positive-degree class gives one upstairs on the torsion cover.
There the residual fractional line is the line of the reduced original
boundary, so logarithmic acyclicity contradicts survival. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 710000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

lemma pole_descent : Component.IntegralPole := by
  intro X Y p fin dom smX smY ι fi D E m c hd he mult hm hc L B s hs st q live
  exact FieldTrace.snc_section_nonzero p hd he mult hm hc L hs st q live

variable {X Y : Scheme.{0}} {f : X ⟶ Sp ℂ} {p : Y ⟶ X} {d m : ℕ} {j : ℤ} {U : X.Line}
    {ι : Type} [Fintype ι] {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData}
    {b : ι → ℕ} {a : X.Raw} {M : ι → X.Line} {s : ι → X.Raw}

lemma residual_map (p : Y ⟶ X) (U : X.Line) (M : ι → X.Line) (b : ι → ℕ) :
    p.lineMap (residual U M b Finset.univ) =
      residual (p.lineMap U) (fun i ↦ p.lineMap (M i)) b Finset.univ := by
  simp only [residual,map_div,map_prod,map_pow]

lemma Branch.after_roots [HodgeComparison] [IsFinite p] [IsProjective (p ≫ f)]
    (h : Branch f U m D b a) (snc : (p ≫ f).SNC E) (mult : ∀ i, (D i).comap p = E i ^ m)
    (roots : ∀ i, ∃ t : Y.Raw, Cyclic.Root (M i) m (s i) p t ∧
      ∀ y, (E i).stalk y = Ideal.span {t y}) (hd : ∀ y, (p ≫ f).rdim y = d) (hj : 0 < j)
    (live : Survives (p ≫ f) d j (p.lineMap (residual U M b Finset.univ))) : False := by
  choose t root cut using roots
  have reg := fun i ↦ (root i).reg
  obtain ⟨_,_,_,Z,q,w,fin,flat,sur,_,iso,_,_,et,top⟩ := h.torsion_cover_etale snc mult cut reg
  have := snc.smooth
  have := top.smooth
  have live' := live.unramified pole_descent snc top (etale_jacobian _ q d)
  rw [residual_map] at live'
  have line := reduced_iso (b := b) (L := fun i ↦ p.lineMap (M i)) (fun i ↦ (h.degrees i).1) iso
  obtain ⟨hr,hc⟩ := reduced_product cut reg q
  have pr : IsProjective ((q ≫ p) ≫ f) := by rw [Category.assoc]; exact Q478.Twist58.projective _ _
  have eq (i) : (D i).comap (q ≫ p) = (E i).comap q ^ m := by
    rw [comap_comp,mult,comap_pow]
  refine h.eliminate (d := d) (p := q ≫ p) (E := fun i ↦ (E i).comap q) ?_ eq ?_ hj hr hc ?_
  · rw [Category.assoc]; exact top
  · rw [Category.assoc]; exact fun z ↦ (rdim_flat_finite (p ≫ f) q z).trans (hd _)
  · rw [Category.assoc]; exact live'.iso line.symm

lemma Branch.prepared_vanish [HodgeComparison] [IsProjective f] (h : Branch f U m D b a)
    (sec : ∀ i, (M i ^ m).Reg (s i) ∧ ∀ x, (D i).stalk x = Ideal.span {s i x})
    (hd : ∀ x, f.rdim x = d) (hj : 0 < j) (live : Survives f d j U) : False := by
  have hm := Nat.zero_lt_of_lt h.order
  obtain ⟨Y,p,E,tower⟩ := root_tower_exists h.snc hm sec Finset.univ
  obtain ⟨fin,flat,sur,pr,top⟩ := tower.properties h.snc
  obtain ⟨hd',live'⟩ := tower.survives pole_descent hm h.degrees sec hd live
  exact h.after_roots top (fun i ↦ by rw [tower.mult,ite_eq_left (Finset.mem_univ i)])
    (fun i ↦ tower.sections i (Finset.mem_univ i)) hd' hj live'

theorem Branch.vanish [HodgeComparison] [IsProjective f] (h : Branch f U m D b a)
    (hd : ∀ x, f.rdim x = d) (hj : 0 < j) : ¬ Survives f d j U := by
  intro live
  obtain ⟨Y,p,fin,flat,sur,pr,tower,branch,M,s,sec⟩ := h.prepare
  obtain ⟨hd',live'⟩ := tower.survives pole_descent (Nat.zero_lt_of_lt h.order) hd live
  exact branch.prepared_vanish sec hd' hj live'

theorem no_exterior_loss [HodgeComparison] : ¬ ExteriorLoss := by
  rintro ⟨X,f,pr,d,j,U,ι,fi,D,m,b,a,hd,hj,h,live⟩
  exact h.vanish hd hj live

#print axioms pole_descent
#print axioms Branch.after_roots
#print axioms Branch.prepared_vanish
#print axioms Branch.vanish
#print axioms no_exterior_loss
end Q478.Power60
