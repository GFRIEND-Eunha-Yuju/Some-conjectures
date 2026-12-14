import Q474.Geometry.LineSearch

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data
  semi_affine_nonempty semi_frameSearch
set_option synthInstance.maxSize 4000

theorem arrowIdeal_data :
    Can (EFIELD k, ESCH k V, INPUT (n : ℕ) (r : projectiveArrow V n) (a : Fin n),
      getE (coordinateIdeal r a)) := by
  eff_intro' k V n r a
  eff_apply coordinateIdeal_data k V (finShape n) r a
  all_goals first | eff | (eff_change getE (a : Fin n); eff)

attribute [local effect] arrowIdeal_data
set_option maxHeartbeats 4000000 in
theorem line_semi : LineSemi := by
  unfold LineSemi
  eff_intro' K Y J t g n m r u hy hs hp hg nc
  rw [← lineSearch_iff J g r u hg nc]
  eff_have : INPUT I : Y.X.IdealSheafData, semi (idealNonzero I)
  · eff_intro I
    eff_apply semi_idealNonzero K Y I hy <;> eff
  eff_have : INPUT (U : Y.X.affineOpens) (l : ℕ) (w : Fin l → Γ(Y.X,U.val))
      (I H : Y.X.IdealSheafData), semi (frameSearch g U w I H)
  · eff_intro U l w I H
    eff_apply semi_frameSearch K Y t g U l w I H hy <;> eff
  unfold lineSearch
  eff

open Q474.Arithmetic Q474.Arithmetic.StackField
theorem effective_prime_open : EffectivePrimeOpen := prime_open_of_line line_semi

theorem answers_of_graph (graph : EffectivePatchGraph) : OriginalAnswers :=
  answers_of_line_graph line_semi graph

end
end Q474.Geometry
