import Q473.ModelBridge.Representatives

noncomputable section
namespace Q473.ModelBridge

variable {R N : Type} [Ring R] [Fintype N]

/-- Dualization reverses multiplication in the coefficient ring. -/
def dualLatticeAction {V : Type} [AddCommGroup V] (a : R →+* Module.End ℤ V) :
    Rᵐᵒᵖ →+* Module.End ℤ (Module.Dual ℤ V) where
  toFun r := (a r.unop).dualMap
  map_zero' := by
    simp only [MulOpposite.unop_zero, map_zero]
    ext φ x
    exact φ.map_zero
  map_one' := by rw [MulOpposite.unop_one, map_one]; rfl
  map_add' r s := by
    rw [MulOpposite.unop_add, map_add]
    ext φ x
    exact φ.map_add _ _
  map_mul' r s := by rw [MulOpposite.unop_mul, map_mul]; rfl

theorem recover_dual_intertwiner (a b : R →+* Module.End ℤ (N → ℤ))
    (e : Module.Dual ℤ (N → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (N → ℤ))
    (h : ∀ r φ, e (dualLatticeAction a r φ) = dualLatticeAction b r (e φ)) :
    ∃ f : (N → ℤ) ≃ₗ[ℤ] (N → ℤ), ∀ r x, f (a r x) = b r (f x) := by
  let ev := Module.evalEquiv ℤ (N → ℤ)
  let f := (ev.trans e.symm.dualMap).trans ev.symm
  have eval (x : N → ℤ) (φ : Module.Dual ℤ (N → ℤ)) : φ (f x) = e.symm φ x := by
    exact Module.apply_evalEquiv_symm_apply ℤ (N → ℤ) φ (e.symm.dualMap (ev x))
  refine ⟨f, fun r x => ?_⟩
  apply ev.injective
  apply LinearMap.ext
  intro φ
  change φ (f (a r x)) = (dualLatticeAction b (MulOpposite.op r) φ) (f x)
  rw [eval, eval]
  have he := h (MulOpposite.op r) (e.symm φ)
  rw [e.apply_symm_apply] at he
  rw [← he, e.symm_apply_apply]
  rfl

/-- The set of actions in fixed coordinates is small even if the given
family is indexed by a larger universe. Representatives are chosen from
that family, using the dual lattice to change sides. -/
theorem jordanZassenhaus_of_opposite
    (hj : JordanZassenhaus.{0} Rᵐᵒᵖ N) : JordanZassenhaus.{1} R N := by
  classical
  intro I V _ coord a
  let c := fun i => Classical.choice (coord i)
  let action (i : I) : R →+* Module.End ℤ (N → ℤ) :=
    (c i).conjRingEquiv.toRingHom.comp (a i)
  let L := Set.range action
  obtain ⟨s, hs, cover⟩ := hj L (fun _ => Module.Dual ℤ (N → ℤ))
    (fun _ => ⟨(Pi.basisFun ℤ N).dualBasis.equivFun⟩)
    (fun j => dualLatticeAction j.val)
  choose pick hp using fun j : L => j.property
  refine ⟨pick '' s, hs.image _, fun i => ?_⟩
  obtain ⟨j, hj, e, he⟩ := cover ⟨_, i, rfl⟩
  obtain ⟨f, hf⟩ := recover_dual_intertwiner (action i) j.val e he
  rw [← hp j] at hf
  refine ⟨pick j, ⟨j, hj, rfl⟩, ((c i).trans f).trans (c (pick j)).symm, ?_⟩
  intro r x
  have eq := hf r (c i x)
  change f (c i (a i r ((c i).symm (c i x)))) =
    c (pick j) (a (pick j) r ((c (pick j)).symm (f (c i x)))) at eq
  rw [LinearEquiv.symm_apply_apply] at eq
  exact (c (pick j)).symm_apply_eq.mpr eq

end Q473.ModelBridge
