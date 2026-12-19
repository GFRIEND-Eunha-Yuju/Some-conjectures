import TestPower60BranchSurvive
import TestPower60TorsionEtale

/-! # Acyclicity at the top of the tower

The line of the reduced boundary is recovered from the quotient of the
weighted line by the excess multiplicities.  Its cut includes none of the
auxiliary ramification. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 710000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {X Y Z : Scheme.{0}} {f : X ⟶ Sp ℂ} {p : Y ⟶ X} {q : Z ⟶ Y}
    {d m : ℕ} {j : ℤ} {U : X.Line} {a : X.Raw} {ι : Type} [Fintype ι]
    {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData} {b : ι → ℕ}
    {L : ι → Y.Line} {t : ι → Y.Raw}

lemma reduced_product (st : ∀ i y, (E i).stalk y = Ideal.span {t i y})
    (reg : ∀ i, (L i).Reg (t i)) (q : Z ⟶ Y) :
    (q.lineMap (∏ i, L i)).Reg (q.rawMap (∏ i, t i)) ∧
      ∀ z, (∏ i, (E i).comap q).stalk z = Ideal.span {q.rawMap (∏ i, t i) z} := by
  have ht : (∏ i, L i).Reg (∏ i, t i) := LineBundle.reg_prod fun i _ ↦ reg i
  refine ⟨ht.pull q,fun z ↦ ?_⟩
  have he := weighted_product (fun _ ↦ 1) st (q z)
  simp only [pow_one] at he
  rw [← comap_prod,stalk_comap,he,Ideal.map_span,Set.image_singleton]
  rfl

/-- The residual twist at an intermediate stage, in terms of the base lines. -/
def residual {T : Scheme.{0}} (V : T.Line) (M : ι → T.Line) (b : ι → ℕ) (w : Finset ι) : T.Line :=
  V / ∏ i ∈ w, M i ^ (b i - 1)

lemma reduced_iso (hb : ∀ i, 0 < b i) {w : Z.Rawˣ}
    (iso : Z.principalLine w * q.lineMap (∏ i, L i ^ b i) = (q ≫ p).lineMap U) :
    (q.lineMap (∏ i, L i)).Isomorphic (q.lineMap (residual (p.lineMap U) L b Finset.univ)) := by
  have he : (∏ i, L i ^ b i) = (∏ i, L i) * ∏ i, L i ^ (b i - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_succ',Nat.sub_add_cancel (hb i)]
  refine LineBundle.isomorphic_iff.mpr ⟨w,?_⟩
  rw [residual,map_div]
  refine mul_right_cancel (show _ * q.lineMap (∏ i, L i ^ (b i - 1)) = _ * _ from ?_)
  rw [div_mul_cancel,mul_assoc,← map_mul,← he,iso,Scheme.Hom.comp_lineMap]
  rfl

lemma Survives.inconsistent {V : X.Line} (h : Survives f d j V) (hj : 0 < j)
    (acyc : ((TopExterior f d).twist V).Acyclic) : False := by
  obtain ⟨K,⟨e⟩,y,hy⟩ := h
  have hc : Subsingleton ((V * K).toMod.H j) :=
    @Function.Injective.subsingleton _ _ _ ((e.twist V).toHom.bijective_H
      (fun x ↦ (e.twist V x).bijective) j).injective (acyc j hj)
  rw [mul_comm] at hc
  exact hy (hc.elim _ _)

theorem Branch.eliminate [HodgeComparison] [IsFinite p] [IsProjective (p ≫ f)]
    (h : Branch f U m D b a) (snc : (p ≫ f).SNC E) (mult : ∀ i, (D i).comap p = E i ^ m)
    (hd : ∀ y, (p ≫ f).rdim y = d) (hj : 0 < j) {V : Y.Line} {v : Y.Raw}
    (reg : V.Reg v) (cut : ∀ y, (∏ i, E i).stalk y = Ideal.span {v y})
    (live : Survives (p ≫ f) d j V) : False := by
  obtain ⟨B,s,hs,eq,van⟩ := h.wedge_vanish snc mult (fun y ↦ (hd y).le)
  have hc : (∏ i, E i).IsCartier := isCartier_prod fun i _ ↦ snc.isCartier i
  obtain ⟨u,hu,_⟩ := unit_quotient hc hs reg eq cut
  have iso : V.Isomorphic B := LineBundle.isomorphic_iff.mpr ⟨u,by rw [← hu.eq_principalLine,div_mul_cancel]⟩
  exact (live.iso iso).inconsistent hj van

#print axioms reduced_product
#print axioms reduced_iso
#print axioms Survives.inconsistent
#print axioms Branch.eliminate
end Q478.Power60
