import DengMetricCocycle

/-! # Isomorphism of two pulled-back holomorphic lines from mixed transition factors

The factors are only required to be holomorphic units on the mixed overlaps.
The resulting isomorphism remembers the actual value in every pair of frames.
-/
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.HolCocycle
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
universe u v
variable {X Y Z : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] {I : Type u} {J : Type v} (C : HolCocycle X I) (B : HolCocycle Y J)
  (a : C(Z,X)) (b : C(Z,Y)) (ha : ∀ z, HolAt a z) (hb : ∀ z, HolAt b z)

def pullFrame (i : I) : (HolSheaf Z).Rawˣ :=
  Units.map (HolSheaf.map a ha).rawMap.toMonoidHom (C.frame i)

theorem pullFrame_val (i : I) (z : Z) :
    vals (C.pullFrame a ha i).val z = vals (C.frame i).val (a z) :=
  HolRing.Hom.value_apply (HolOs.pull a (ha z)) ((C.frame i).val (a z))

theorem pullFrame_reg {i : I} {z : Z} (hi : a z ∈ C.domain i) :
    ((HolSheaf.map a ha).lineMap C.line).RegAt z (C.pullFrame a ha i) :=
  (HolSheaf.map a ha).regAt_lineMap (x := z) (C.regular hi)

theorem mixed_iso (d : I → J → Z → ℂ)
    (hol : ∀ i j z, a z ∈ C.domain i → b z ∈ B.domain j → HolAt (d i j) z)
    (ne : ∀ i j z, a z ∈ C.domain i → b z ∈ B.domain j → d i j z ≠ 0)
    (left : ∀ i k j z, a z ∈ C.domain i → a z ∈ C.domain k → b z ∈ B.domain j →
      C.factor i k (a z) * d k j z = d i j z)
    (right : ∀ i j k z, a z ∈ C.domain i → b z ∈ B.domain j → b z ∈ B.domain k →
      d i j z * B.factor j k (b z) = d i k z) :
    ∃ g : (HolSheaf Z).Rawˣ, LineBundle.principal (HolSheaf Z) g * (HolSheaf.map a ha).lineMap C.line =
        (HolSheaf.map b hb).lineMap B.line ∧
      ∀ i j z, a z ∈ C.domain i → b z ∈ B.domain j →
        vals g.val z * vals (C.frame i).val (a z) = d i j z * vals (B.frame j).val (b z) := by
  let f (z : Z) := d (C.anchor (a z)) (B.anchor (b z)) z
  have eq (i j z) (hi : a z ∈ C.domain i) (hj : b z ∈ B.domain j) :
      f z * vals (C.frame i).val (a z) = d i j z * vals (B.frame j).val (b z) := by
    rw [C.value_frame hi,B.value_frame hj,mul_comm, left _ _ _ _ hi (C.mem_anchor _) (B.mem_anchor _),
      right _ _ _ _ hi hj (B.mem_anchor _)]
  let L := (HolSheaf.map a ha).lineMap C.line
  let N := (HolSheaf.map b hb).lineMap B.line
  obtain ⟨s,hs,he⟩ := exists_vals_of_holAt (N/L) f (by
    intro z
    let i := C.anchor (a z)
    let j := B.anchor (b z)
    have hi := C.mem_anchor (a z)
    have hj := B.mem_anchor (b z)
    refine ⟨B.pullFrame b hb j * (C.pullFrame a ha i)⁻¹,?_,?_⟩
    · rw [div_eq_mul_inv]; exact (B.pullFrame_reg b hb hj).mul (C.pullFrame_reg a ha hi).inv
    · apply (hol i j z hi hj).congr
      filter_upwards [a.continuous.continuousAt.eventually ((C.opened i).eventually_mem hi),
        b.continuous.continuousAt.eventually ((B.opened j).eventually_mem hj)] with t ht hu
      rw [Pi.div_apply,Units.val_mul,map_mul,Pi.mul_apply,vals_inv,Pi.inv_apply,
        B.pullFrame_val,C.pullFrame_val,← div_eq_mul_inv,div_div_eq_mul_div,eq _ _ _ ht hu,
        mul_div_cancel_right₀ _ (vals_ne _ _)])
  have h : IsUnit s := Pi.isUnit_iff.mpr fun z => vals_isUnit.mp (by
    rw [he]; exact ne _ _ _ (C.mem_anchor _) (B.mem_anchor _))
  refine ⟨h.unit,LineBundle.principal_mul_eq_iff.mpr hs,fun i j z hi hj => ?_⟩
  change vals s z * _ = _
  rw [he,eq i j z hi hj]

#print axioms mixed_iso
end Positive.Active.Deng.HolCocycle
end
