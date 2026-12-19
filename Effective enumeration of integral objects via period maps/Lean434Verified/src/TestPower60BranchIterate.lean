import TestPower60BranchPropagate

/-! # Iteration of the pole bound with the exact residual multiplicity

At a label of weight b we use c = m-b, strictly less than the ramification
index. Only that label enters the trace, not any other branch component. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 710000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {X Y : Scheme.{0}} {f : X ⟶ Sp ℂ} {p : Y ⟶ X}
    {d m : ℕ} {j : ℤ} {U : X.Line} {ι : Type} [Fintype ι]
    {D : ι → X.IdealSheafData} {E : ι → Y.IdealSheafData}
    {b : ι → ℕ} {M : ι → X.Line} {s : ι → X.Raw} {w : Finset ι}

omit [Fintype ι] in
lemma singleton_snc (h : f.SNC D) (k : ι) : f.SNC (fun _ : Unit ↦ D k) :=
  h.restrict (show Function.Injective (fun _ : Unit ↦ k) from fun _ _ _ ↦ Subsingleton.elim _ _)

theorem RootTower.survives (tower : RootTower f D M m s p E w)
    (trace : Component.IntegralPole) (hm : 0 < m) (hb : ∀ i, 0 < b i ∧ b i < m)
    (sec : ∀ i, (M i ^ m).Reg (s i) ∧ ∀ x, (D i).stalk x = Ideal.span {s i x})
    (hd : ∀ x, f.rdim x = d) (h : Survives f d j U) :
    (∀ y, (p ≫ f).rdim y = d) ∧ Survives (p ≫ f) d j (p.lineMap (residual U M b w)) := by
  induction tower with
  | base => simpa [residual] using And.intro hd h
  | @step Y Z p q E R w k t prev fresh pr old hf hl hs rep below above cut rest top ih =>
    have reg := (sec k).1.pull p
    rw [map_pow] at reg
    have hk (y : Y) : (E k).stalk y = Ideal.span {p.rawMap (s k) y} := by
      rw [← below,stalk_comap,(sec k).2,Ideal.map_span,Set.image_singleton,p.rawMap_apply]
    have jac := rep.single_correction hm reg old k hk ih.1
    have hc : m - b k < m := Nat.sub_lt hm (hb k).1
    have st (z : Z) : ((∏ _ : Unit, R k) ^ (m-b k)).stalk z = Ideal.span {(t ^ (m-b k)) z} := by
      simp only [Fintype.prod_unique,stalk_pow,cut,Ideal.span_singleton_pow,Pi.pow_apply]
    rw [Category.assoc,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    refine ⟨fun z ↦ (rep.single_rdim hm reg old k hk z).trans (ih.1 _),?_⟩
    refine ih.2.propagate trace (singleton_snc old k) (singleton_snc top k) (fun _ ↦ above)
      hm hc (rep.root.reg.pow (m-b k)) st jac ?_
    have eq := residual_balance M b w k fresh (hb k) U (q ≫ p)
    rw [Scheme.Hom.comp_lineMap] at eq
    exact eq

lemma Survives.unramified [IsProjective f] [IsFinite p] [Flat p] [Surjective p]
    (h : Survives f d j U) (trace : Component.IntegralPole)
    (snc : f.SNC D) (top : (p ≫ f).SNC (fun i ↦ (D i).comap p))
    (jac : Nonempty (((p.map𝒪.pullMod (TopExterior f d)).twist (1 : Y.Line)).Equiv
      (TopExterior (p ≫ f) d))) : Survives (p ≫ f) d j (p.lineMap U) := by
  refine h.propagate trace snc top (m := 1) (c := 0) (fun i ↦ (pow_one _).symm)
    (by decide) (by decide) (LineBundle.reg_one _) (fun y ↦ ?_) jac rfl
  simp

#print axioms singleton_snc
#print axioms RootTower.survives
#print axioms Survives.unramified
end Q478.Power60
