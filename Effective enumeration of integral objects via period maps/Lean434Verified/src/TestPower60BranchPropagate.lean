import TestPower60BranchEndpoint
import TestPower60ComponentPole
import TestPower60RamifyRootCorrection
import TestPower60SingleCorrection

/-! # Transport of a nonzero class through ramification

The Jacobian contributes the line `B`, whereas the trace allows the line
`C`. They agree for auxiliary hyperplanes, but not for the original branch
labels. Their difference is recorded in the residual twist. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 710000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {X Y : Scheme.{0}} {f : X ⟶ Sp ℂ} {p : Y ⟶ X}
    {d m c : ℕ} {j : ℤ} {U : X.Line} {ι : Type}
    {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData}
    {B C V : Y.Line} {s : Y.Raw}

lemma Survives.propagate [IsProjective f] [IsFinite p] [Flat p] [Surjective p] [Fintype ι]
    (h : Survives f d j U) (trace : Component.IntegralPole)
    (snc : f.SNC D) (top : (p ≫ f).SNC E) (mult : ∀ i, (D i).comap p = E i ^ m)
    (hm : 0 < m) (hc : c < m) (reg : C.Reg s)
    (cut : ∀ y, ((∏ i, E i) ^ c).stalk y = Ideal.span {s y})
    (jac : Nonempty (((p.map𝒪.pullMod (TopExterior f d)).twist B).Equiv (TopExterior (p ≫ f) d)))
    (balance : B * V = C * p.lineMap U) : Survives (p ≫ f) d j V := by
  obtain ⟨K,model,live⟩ := h
  refine ⟨_,canonical_pull p model jac,?_⟩
  have eq : B * p.lineMap K * V = C * p.lineMap (K * U) := by
    rw [map_mul, mul_right_comm, balance]; ac_rfl
  rw [eq]
  exact Component.pole_of_integral trace f p snc top mult hm hc _ _ reg cut live

lemma Survives.auxiliary [IsProjective f] [IsFinite p] [Flat p] [Surjective p]
    (h : Survives f d j U) (trace : Component.IntegralPole)
    (hm : 0 < m) (hd : ∀ x, f.rdim x = d) (cover : AuxStep f D m p) :
    (∀ y, (p ≫ f).rdim y = d) ∧ Survives (p ≫ f) d j (p.lineMap U) := by
  obtain ⟨α,fin,a,r,hyp,sq⟩ := cover
  let := Fintype.ofFinite α
  have up := Ramify.projective_snc hm sq hyp
  have hD : f.SNC (Ramify.hyperplane a) := hyp.restrict Sum.inl_injective
  have hE : (p ≫ f).SNC (Ramify.hyperplane r) := up.restrict Sum.inl_injective
  have ca : (∏ i, Ramify.hyperplane r i).IsCartier := isCartier_prod fun i _ ↦ hE.isCartier i
  obtain ⟨B,b,hb,cut⟩ := (ca.pow (m-1)).exists_line
  obtain ⟨e,_⟩ := Ramify.projective_correction hm sq hyp (fun x ↦ (hd x).le) hb cut
  have := hD.smooth
  have := hE.smooth
  exact ⟨fun y ↦ (rdim_flat_finite f p y).trans (hd _),
    h.propagate trace hD hE (Ramify.projective_mult sq) hm (by omega : m-1 < m) hb cut
      (B := B) ⟨e⟩ rfl⟩

theorem AuxTower.survives (tower : AuxTower f D m p) (trace : Component.IntegralPole)
    (hm : 0 < m) (hd : ∀ x, f.rdim x = d) (h : Survives f d j U) :
    (∀ y, (p ≫ f).rdim y = d) ∧ Survives (p ≫ f) d j (p.lineMap U) := by
  induction tower with
  | base => simpa using And.intro hd h
  | @step Y Z p q prev pr hf hl hs cover ih =>
    rw [Category.assoc,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    exact ih.2.auxiliary trace hm ih.1 cover

private lemma cancel_excess {G : Type*} [CommGroup G] (P R T S : G) :
    P * R * (T / (R * S)) = P * (T / S) := by
  refine mul_right_cancel (show _ * (R * S) = _ * _ from ?_)
  calc
    _ = P * R * T := by rw [mul_assoc (P * R), div_mul_cancel]
    _ = P * R * (T / S * S) := by rw [div_mul_cancel]
    _ = _ := by ac_rfl

lemma residual_balance [Fintype ι] (M : ι → X.Line) (b : ι → ℕ) (w : Finset ι) (k : ι)
    (fresh : k ∉ w) (hb : 0 < b k ∧ b k < m) (U : X.Line) (p : Y ⟶ X) :
    (p.lineMap (M k)) ^ (m-1) * p.lineMap (residual U M b (insert k w)) =
      (p.lineMap (M k)) ^ (m-b k) * p.lineMap (residual U M b w) := by
  rw [show m-1 = m-b k + (b k-1) by omega,pow_add]
  simp only [residual,Finset.prod_insert fresh,map_div,map_mul,map_pow]
  exact cancel_excess ..

#print axioms Survives.propagate
#print axioms Survives.auxiliary
#print axioms AuxTower.survives
#print axioms residual_balance
end Q478.Power60
