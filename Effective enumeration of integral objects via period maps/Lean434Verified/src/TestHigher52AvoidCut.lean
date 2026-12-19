import TestHigher52MorseGG
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! A smooth hyperplane chosen simultaneously with a dimension drop on a prescribed
closed set. We avoid generic points of its components, not the whole closed set. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {A : X.Line} {E : Set X}

theorem height_lt_of_proper [IsIntegral X] [Smooth π] (hp : Numerical.Pure π d)
    (hE : IsClosed E) (ho : Eᶜ.Nonempty) : ∀ x ∈ E, Order.height x < d := by
  intro x hx
  have hl : x < genericPoint X := by
    refine lt_of_le_not_ge (genericPoint_specializes x) ?_
    intro h
    obtain ⟨y,hy⟩ := ho
    exact hy ((genericPoint_specializes y).mem_closed hE
      ((show x ⤳ genericPoint X from h).mem_closed hE hx))
  have hg : Order.height (genericPoint X) = d :=
    WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
      (fun y ↦ genericPoint_specializes y)).symm.trans hp.dim)
  rw [← hg]
  exact Order.height_strictMono hl ((Order.height_mono hl.le).trans_lt (by rw [hg]; simp))

/-- Strengthening of `Numerical.hyperplane`: the pullback of `E` drops in the
same step as the ambient dimension, even for reducible `E`. -/
theorem hyperplane_drop [IsIntegral X] [IsProjective π] [Smooth π]
    (ha : A.IsVeryAmple π) (hp : Numerical.Pure π (d+1))
    (hE : IsClosed E) (he : ∀ x ∈ E, Order.height x < (d+1 : ℕ)) :
    ∃ (Z : Scheme.{0}) (_ : Nonempty Z) (j : Z ⟶ X) (_ : IsClosedImmersion j)
      (_ : IsProjective (j ≫ π)) (_ : Smooth (j ≫ π)) (_ : Numerical.Pure (j ≫ π) d)
      (s : X.Raw), Cut j A s ∧ ∀ z ∈ j ⁻¹' E, Order.height z < d := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨W,hW,hcl,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hE
  have := hW.to_subtype
  let g (i : W) := (hir _ i.property).genericPoint
  have hg (i : W) : IsGenericPoint (g i) i.val :=
    (hir _ i.property).isGenericPoint_genericPoint (hcl _ i.property)
  have h : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι, _, t, ht, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  have hu : ∀ᶠ c in generalCoefficients ι ℂ, ∀ i : W,
      IsUnit ((0 + ∑ j, π.spCoord (c j) * t j) (g i)) := by
    exact eventually_all.mpr fun i ↦ π.eventually_isUnit_sum 0 (ht.exists_isUnit (g i))
  obtain ⟨c,hu,I,hI,hb⟩ := (hu.and (h.bertini A.reg_zero ht.reg
    (ht.hasCoords.jetSeparatesAt π))).exists
  let s : X.Raw := ∑ i, π.spCoord (c i) * t i
  have hs : Cuts I A s := ⟨π.reg_sum_spCoord ht.reg c, by simpa only [zero_add] using hI⟩
  have hc : Cut I.subschemeι A s :=
    ⟨by rwa [I.ker_subschemeι], fun x =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hs.regular (hb.isCartier none) x)⟩
  have := IsProjective.of_isClosedImmersion I.subschemeι
  refine ⟨_, ?_, I.subschemeι, inferInstance, inferInstance,
    (hb.stratum_one none I.ker_subschemeι).smooth, ?_, s, hc, ?_⟩
  · have : Nontrivial X := nontrivial_of_dim (by rw [hp.dim]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨x,hx⟩ := exists_zero ha hs.reg
    obtain ⟨z,-⟩ := not_not.mp (mt (hc.unit_iff x).mpr hx)
    exact ⟨z⟩
  · intro z
    have hrd := (hb.sncAt (I.subschemeι z)).rdim_stratum_range
      (e := fun _ : Unit => none) (fun _ _ _ => rfl) (by rw [iSup_const]; exact I.ker_subschemeι)
    rw [hp _, Nat.card_unique] at hrd
    exact (Nat.succ.inj hrd).symm
  · intro z hz
    change I.subschemeι z ∈ E at hz
    rw [hcov] at hz
    obtain ⟨U,hU,hz⟩ := hz
    let i : W := ⟨U,hU⟩
    have hm : g i ∈ E := by rw [hcov]; exact ⟨U,hU,(hg i).mem⟩
    have hlt : I.subschemeι z < g i := by
      have hle : I.subschemeι z ≤ g i := (hg i).specializes hz
      refine lt_of_le_not_ge hle ?_
      intro hrev
      have heq : I.subschemeι z = g i := (Specializes.antisymm hrev ((hg i).specializes hz)).eq
      have hunit : IsUnit (s (g i)) := by simpa only [zero_add] using hu i
      exact (hc.unit_iff (g i)).mp hunit ⟨z,heq⟩
    have hle := lt_of_le_of_lt (Order.height_add_one_le hlt) (he _ hm)
    rw [I.subschemeι.height_of_isClosedImmersion, Nat.cast_succ] at hle
    exact lt_of_not_ge fun hn => hle.not_ge (add_le_add hn le_rfl)

#print axioms height_lt_of_proper
#print axioms hyperplane_drop
end Positive.Active.Deng.Higher52
end
