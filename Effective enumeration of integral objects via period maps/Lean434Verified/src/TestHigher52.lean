import TestResolveRank44

/-! Remove the entire fixed Cartier factor of a line-valued sheaf map.
The quotient is an honest sheaf epimorphism, also on the exceptional locus. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open Scheme.IdealSheafData Positive.TheoremSix.FibreModification
namespace Positive.Active.Deng.Higher52
open SatSingular.ResolveRank44
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {X Z : Scheme.{0}} {M : ModSh.{0,0,0} X.𝒪} {L : X.Line}

theorem remove_fixed_part [IsIntegral X] [CompactSpace X] (t : Z ⟶ X) (u : M.Hom L.toMod)
    (I : X.IdealSheafData) (hi : ∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range (u x)))
    (hc : (I.comap t).IsCartier) :
    ∃ q : (t.map𝒪.pullMod M).Hom (t.lineMap L / cartierLine (I.comap t)).toMod,
      (∀ z, Surjective (q z)) ∧
      ∀ (z : Z) (w : M (t z)), cartierSection (I.comap t) z *
        (show Z.Os z from q z (t.map𝒪.unitMod M z w)) = t.mapOs z (u (t z) w) := by
  let s := cartierSection (I.comap t)
  let B := t.lineMap L / cartierLine (I.comap t)
  have hs := cuts_cartier hc
  have hd (z : Z) (w : M (t z)) : s z ∣ t.mapOs z (u (t z) w) := by
    apply Ideal.mem_span_singleton.mp
    rw [← hs.stalk z,stalk_comap,hi]
    exact Ideal.mem_map_of_mem _ (show u (t z) w ∈ LinearMap.range (u (t z)) from ⟨w,rfl⟩)
  choose v hv using hd
  let a : ModSh.Map t.map𝒪 M B.toMod := {
    stalk := fun z ↦ {
      toFun := v z
      map_add' := by
        intro x y
        change v z (x+y) = v z x + v z y
        apply (mul_cancel_left_mem_nonZeroDivisors (hs.regular hc z)).mp
        change s z * v z (x+y) = s z * (v z x + v z y)
        rw [mul_add,← hv,← hv,← hv,map_add,map_add]
      map_smul' := by
        intro c x
        change v z (c • x) = t.mapOs z c * v z x
        apply (mul_cancel_left_mem_nonZeroDivisors (hs.regular hc z)).mp
        change s z * v z (c • x) = s z * (t.mapOs z c * v z x)
        rw [mul_left_comm,← hv,← hv,map_smul]
        exact map_mul (t.mapOs z) _ _ }
    good := by
      refine Sheets.map_pull_iff.mpr fun z w hw ↦ ?_
      change B.RegAt z (fun y ↦ v y (w (t y)))
      apply (hs.reg z).div (Eventually.of_forall (hs.regular hc))
      have e : s * (fun y ↦ v y (w (t y))) = t.rawMap (fun x ↦ u x (w x)) :=
        funext fun y ↦ (hv y _).symm
      dsimp only [B]
      rw [mul_div_cancel,e]
      exact (LineBundle.toMod_regAt.mp (u.regAt hw)).pull t z }
  have he (z : Z) (w : M (t z)) : s z * (show Z.Os z from a.fromPull z (t.map𝒪.unitMod M z w)) =
      t.mapOs z (u (t z) w) := by
    rw [ModSh.Map.fromPull_unitMod]
    exact (hv z w).symm
  refine ⟨a.fromPull,?_,he⟩
  intro z
  obtain ⟨w,hw⟩ := pivot t u I hi hc z
  have hunit : IsUnit (show Z.Os z from a.fromPull z (t.map𝒪.unitMod M z w)) := by
    apply (span_le_mul_iff (hs.regular hc z)).mp
    rw [he,← hs.stalk,hw]
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hunit
  intro y
  refine ⟨((show Z.Os z from y) * b) • (t.map𝒪.unitMod M z w),?_⟩
  rw [map_smul]
  change (show Z.Os z from y) * b * (show Z.Os z from a.fromPull z (t.map𝒪.unitMod M z w)) = y
  rw [mul_assoc,mul_comm b,hb,mul_one]

#print axioms remove_fixed_part
end Positive.Active.Deng.Higher52
end
