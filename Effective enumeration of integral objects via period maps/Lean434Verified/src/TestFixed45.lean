import TestMovableDiv45

/-! # Finite fixed curves and simultaneous avoidance of stalk ideals -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular.Fixed45
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) {E : Set X} {L : X.Line}

/-- Generic point of the closed image, in the ambient scheme. -/
def curvePoint (t : Numerical.Test X) : X :=
  letI := t.integral
  t.i (genericPoint t.C)

theorem curvePoint_isGeneric (t : Numerical.Test X) :
    IsGenericPoint (curvePoint t) (Set.range t.i) := by
  have := t.integral
  have := t.closed
  have h := (genericPoint_spec t.C).image t.i.continuous
  rw [Set.image_univ, t.i.isClosedEmbedding.isClosed_range.closure_eq] at h
  exact h

theorem curvePoint_eq_iff (t u : Numerical.Test X) :
    curvePoint t = curvePoint u ↔ Set.range t.i = Set.range u.i := by
  constructor
  · intro h
    rw [← (curvePoint_isGeneric t).def, ← (curvePoint_isGeneric u).def, h]
  · intro h
    exact (curvePoint_isGeneric t).eq (h.symm ▸ curvePoint_isGeneric u)

section Surface
variable [IsIntegral X] [IsProjective π]
attribute [local instance] IsProjective.isProper

include π in
/-- Every test image inside `E` is already a member of any finite closed
irreducible cover of `E`: strict containment would force the generic point of `X`
to have height at least three. No smoothness or choice of a Cartier equation is required. -/
theorem finite_test_ranges (hd : topologicalKrullDim X = 2)
    (hE : IsClosed E) (hne : Eᶜ.Nonempty) :
    {W : Set X | ∃ t : Numerical.Test X, Set.range t.i ⊆ E ∧ Set.range t.i = W}.Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨S,hS,hcl,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hE
  refine hS.subset ?_
  rintro _ ⟨t,ht,rfl⟩
  have := t.integral
  have := t.closed
  have hη := curvePoint_isGeneric t
  have hm := ht hη.mem
  rw [hcov] at hm
  obtain ⟨W,hW,hw⟩ := hm
  let w := (hir W hW).genericPoint
  have hg : IsGenericPoint w W := (hir W hW).isGenericPoint_genericPoint (hcl W hW)
  have hwE : w ∈ E := by rw [hcov]; exact ⟨W,hW,hg.mem⟩
  have hproper : w < genericPoint X := by
    refine lt_of_le_not_ge (genericPoint_specializes w) ?_
    intro h
    obtain ⟨x,hx⟩ := hne
    exact hx ((genericPoint_specializes x).mem_closed hE
      ((show w ⤳ genericPoint X from h).mem_closed hE hwE))
  have heq : curvePoint t = w := by
    by_contra hne'
    have hlt : curvePoint t < w := lt_of_le_not_ge (hg.specializes hw)
      (fun h ↦ hne' (Specializes.antisymm h (hg.specializes hw)).eq)
    have h1 : Order.height (curvePoint t) = 1 := by
      unfold curvePoint
      rw [t.i.height_of_isClosedImmersion]
      exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint t.C)
        (fun y ↦ genericPoint_specializes y)).symm.trans t.dim)
    have h2 : Order.height (genericPoint X) = 2 :=
      WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
        (fun y ↦ genericPoint_specializes y)).symm.trans hd)
    have h := (add_le_add_left (Order.height_add_one_le hlt) 1).trans
      (Order.height_add_one_le hproper)
    rw [h1,h2] at h
    norm_num at h
  rw [← hη.def, heq, hg.def]
  exact hW

include π in
/-- One representative per image, all lying inside `E`, with the same
ambient generic point as any test they represent. -/
theorem exists_finite_tests_in (hd : topologicalKrullDim X = 2)
    (hE : IsClosed E) (hne : Eᶜ.Nonempty) :
    ∃ T : Finset (Numerical.Test X), (∀ u ∈ T, Set.range u.i ⊆ E) ∧
      Set.InjOn curvePoint (T : Set (Numerical.Test X)) ∧
      ∀ t : Numerical.Test X, Set.range t.i ⊆ E →
        ∃ u ∈ T, Set.range t.i = Set.range u.i ∧ curvePoint t = curvePoint u := by
  classical
  let R := {W : Set X | ∃ t : Numerical.Test X, Set.range t.i ⊆ E ∧ Set.range t.i = W}
  have hR : R.Finite := finite_test_ranges π hd hE hne
  have := hR.to_subtype
  choose f hf he using fun W : R ↦ (show ∃ t : Numerical.Test X,
    Set.range t.i ⊆ E ∧ Set.range t.i = W.val from W.property)
  obtain ⟨T,hT⟩ := (Set.finite_range f).exists_finset_coe
  have mem (u : Numerical.Test X) : u ∈ T ↔ u ∈ Set.range f := by
    change u ∈ (T : Set _) ↔ _
    rw [hT]
  refine ⟨T,?_,?_,?_⟩
  · intro u hu
    obtain ⟨W,rfl⟩ := (mem u).mp hu
    exact hf W
  · rw [hT]
    rintro _ ⟨W,rfl⟩ _ ⟨Z,rfl⟩ h
    exact congrArg f (Subtype.ext ((he W).symm.trans (((curvePoint_eq_iff _ _).mp h).trans (he Z))))
  · intro t ht
    let W : R := ⟨Set.range t.i,t,ht,rfl⟩
    exact ⟨f W,(mem _).mpr (Set.mem_range_self W),(he W).symm,
      (curvePoint_eq_iff _ _).mpr (he W).symm⟩

include π in
/-- Minimal range-only interface. -/
theorem exists_finite_tests (hd : topologicalKrullDim X = 2)
    (hE : IsClosed E) (hne : Eᶜ.Nonempty) :
    ∃ T : Finset (Numerical.Test X), ∀ t : Numerical.Test X, Set.range t.i ⊆ E →
      ∃ u ∈ T, Set.range t.i = Set.range u.i := by
  obtain ⟨T,_,_,h⟩ := exists_finite_tests_in π hd hE hne
  refine ⟨T,fun t ht ↦ ?_⟩
  obtain ⟨u,hu,he,_⟩ := h t ht
  exact ⟨u,hu,he⟩
end Surface

/-- A finite family of stalk ideals can be avoided in any nonzero complex
linear system if each can be avoided separately. The extra index `none`
excludes the zero section even when the family is empty. -/
theorem avoid_stalk_ideals {ι : Type*} [Finite ι] (x : ι → X)
    (I : ∀ i, Ideal (X.Os (x i))) (V : Submodule ℂ (S π L.toMod)) (hV : V ≠ ⊥)
    (h : ∀ i, ∃ (a : X.Raw) (ha : L.Reg a), L.sectionOfReg a ha ∈ V ∧ a (x i) ∉ I i) :
    ∃ (a : X.Raw) (ha : L.Reg a), L.sectionOfReg a ha ∈ V ∧ a ≠ 0 ∧ ∀ i, a (x i) ∉ I i := by
  let bad (i : ι) : Submodule ℂ V :=
    { carrier := {a | (show L.toMod.Sections from a.val) (x i) () ∈ I i}
      zero_mem' := (I i).zero_mem
      add_mem' := fun ha hb ↦ (I i).add_mem ha hb
      smul_mem' := fun c _ ha ↦ (I i).mul_mem_left (π.spCoord c (x i)) ha }
  let p : Option ι → Submodule ℂ V := fun i ↦ i.elim ⊥ bad
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | i) e
    · obtain ⟨a,ha,hn⟩ := (Submodule.ne_bot_iff V).mp hV
      have hm : (⟨a,ha⟩ : V) ∈ p none := by rw [e]; exact Submodule.mem_top
      exact hn (congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hm))
    · obtain ⟨a,ha,hv,hn⟩ := h i
      have hm : (⟨L.sectionOfReg a ha,hv⟩ : V) ∈ p (some i) := by rw [e]; exact Submodule.mem_top
      exact hn hm
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  let b : L.toMod.Sections := v.val
  let a : X.Raw := fun y ↦ b y ()
  have ha : L.Reg a := L.reg_sections b
  refine ⟨a,ha,?_,?_,fun i ↦ hv (some i)⟩
  · have he : L.sectionOfReg a ha = b := by ext y; rfl
    rw [he]
    exact v.property
  · intro e
    apply hv none
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    change b = 0
    ext y
    exact congrFun e y

/-- Simultaneously avoid the prescribed powers of the local equations at
curve generic points, within a prescribed nonzero subsystem of sections. -/
theorem avoid_powers_in (T : Finset (Numerical.Test X))
    (s : Numerical.Test X → X.Raw) (m : Numerical.Test X → ℕ)
    (V : Submodule ℂ (S π L.toMod)) (hV : V ≠ ⊥)
    (h : ∀ t ∈ T, ∃ (a : X.Raw) (ha : L.Reg a), L.sectionOfReg a ha ∈ V ∧
      ¬ s t (curvePoint t) ^ m t ∣ a (curvePoint t)) :
    ∃ (a : X.Raw) (ha : L.Reg a), L.sectionOfReg a ha ∈ V ∧ a ≠ 0 ∧
      ∀ t ∈ T, ¬ s t (curvePoint t) ^ m t ∣ a (curvePoint t) := by
  obtain ⟨a,ha,hv,hn,hg⟩ := avoid_stalk_ideals π (fun t : T ↦ curvePoint t.val)
    (fun t ↦ Ideal.span {s t.val (curvePoint t.val) ^ m t.val}) V hV (by
      intro t
      obtain ⟨a,ha,hv,hn⟩ := h t.val t.property
      exact ⟨a,ha,hv,mt Ideal.mem_span_singleton.mp hn⟩)
  exact ⟨a,ha,hv,hn,fun t ht ↦ mt Ideal.mem_span_singleton.mpr (hg ⟨t,ht⟩)⟩

include π in
/-- Complete linear system version. The bound may depend on the curve;
for a common bound `m` pass `fun _ ↦ m`. -/
theorem avoid_powers (T : Finset (Numerical.Test X))
    (s : Numerical.Test X → X.Raw) (m : Numerical.Test X → ℕ) (hL : Eff L)
    (h : ∀ t ∈ T, ∃ a : X.Raw, L.Reg a ∧ ¬ s t (curvePoint t) ^ m t ∣ a (curvePoint t)) :
    ∃ a : X.Raw, L.Reg a ∧ a ≠ 0 ∧ ∀ t ∈ T, ¬ s t (curvePoint t) ^ m t ∣ a (curvePoint t) := by
  have hv : (⊤ : Submodule ℂ (S π L.toMod)) ≠ ⊥ := by
    obtain ⟨a,ha,y,hy⟩ := hL
    refine (Submodule.ne_bot_iff _).mpr ⟨L.sectionOfReg a ha,Submodule.mem_top,?_⟩
    intro e
    exact hy.ne_zero (congrArg (fun b : L.toMod.Sections ↦ b y ()) e)
  obtain ⟨a,ha,_,hn,hg⟩ := avoid_powers_in π T s m ⊤ hv (by
    intro t ht
    obtain ⟨a,ha,hn⟩ := h t ht
    exact ⟨a,ha,Submodule.mem_top (M := S π L.toMod),hn⟩)
  exact ⟨a,ha,hn,hg⟩

end Positive.Active.Deng.SatSingular.Fixed45
end
