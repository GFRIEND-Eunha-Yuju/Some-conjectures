import Q473.CountBridge.Splitting

/-! # The geometric generic point and its actual fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k] {X B : Scheme.{u}} {good : VarietyProperty.{u}}

theorem good_geometricFiber (x : X ⟶ B) (β : B ⟶ ptSpec k)
    (hg : (onParameters x β Set.univ).goodFibers good)
    {L : Type u} [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ B) :
    good L (pullback x b) (pullback.snd x b) := by
  refine hg L b (Set.subset_univ _) _ _ (pullback.fst x b)
    (pullback.condition (f := x) (g := b)) (Set.subset_univ _) ?_
  intro W a c hf hs
  exact pullback.hom_ext hf hs

noncomputable def geometricGenericPoint (B : Scheme.{u}) [IsIntegral B] :
    ptSpec (AlgebraicClosure B.functionField) ⟶ B :=
  Spec.algebraMap B.functionField (AlgebraicClosure B.functionField) ≫
    B.fromSpecStalk (genericPoint B)

theorem geometricGenericPoint_apply (B : Scheme.{u}) [IsIntegral B]
    (p : ptSpec (AlgebraicClosure B.functionField)) :
    geometricGenericPoint B p = genericPoint B := by
  have : Subsingleton (Spec B.functionField) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum B.functionField).injective
      (Subsingleton.elim (α := PrimeSpectrum B.functionField) _ _)⟩
  rw [geometricGenericPoint, Scheme.Hom.comp_apply]
  exact (congrArg (fun t => B.fromSpecStalk (genericPoint B) t)
    (Subsingleton.elim (α := Spec B.functionField) _ _)).trans
      Scheme.fromSpecStalk_closedPoint

theorem good_geometricGenericFiber [IsIntegral B] (x : X ⟶ B) (β : B ⟶ ptSpec k)
    (hg : (onParameters x β Set.univ).goodFibers good) :
    good (AlgebraicClosure B.functionField) (pullback x (geometricGenericPoint B))
      (pullback.snd x (geometricGenericPoint B)) :=
  good_geometricFiber x β hg (geometricGenericPoint B)

end Q473.CountBridge
