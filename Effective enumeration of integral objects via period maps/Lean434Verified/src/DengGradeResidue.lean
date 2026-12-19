import DengGradedFrame

/-! # Change of frame in the residue quotient on the interior

The stalk on an overlap is the same module, with two presentations.
Take residues only on the interior, where restriction to the punctured
neighbourhood still remembers the centre. -/
noncomputable section
open Filter Topology Module AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Deng.GradedFrame
open BlockRead AlgebraicBlocks Positive.Active.Higgs.Plucker.GeneralSNC.Descent
variable {Y : SchFT ℂ} {D : Set Y.X} {k n m l d : ℕ} (S : System D k) {i j x : Y.ratPt}
    {P Q : Y.ratPt → Submodule ℂ (Cn k)}

theorem chartEval_rep (u : S.bundle x) (i : Y.ratPt) :
    chartEval S i x u = repVec ((S.coords i x).symm u) x := by
  funext t
  let w := (S.coords i x).symm u t
  change fibreEval x w = w.rep x
  have he := value_holGerm w.holAt_rep
  rw [HolOs.holGerm_rep] at he
  exact he

/-- Independence of the actual ambient vector. No transition matrix or
trivialization is supplied as an overlap hypothesis. -/
theorem chartEval_change (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hx : x.val.support ∉ D) (u : S.bundle x) :
    (S.chart i).basis x (chartEval S i x u) = (S.chart j).basis x (chartEval S j x u) := by
  have he : (S.chart i).read x ((S.coords i x).symm u) =
      (S.chart j).read x ((S.coords j x).symm u) := by
    rw [← S.coords_val i hi,← S.coords_val j hj,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [Patch.read_apply,Patch.read_apply,germ_eq] at he
  simp only [punct,away,eventually_comap] at he
  rw [chartEval_rep,chartEval_rep]
  exact he.self_of_nhdsWithin hx ⟨x,hx⟩ rfl

/-- The expansion of a projected section in a stalk basis, evaluated on
its lower-step lifts, is correct modulo the image of the upper step. -/
theorem residue_expansion (i : Y.ratPt) (h : S.prolong P ≤ S.prolong Q)
    (A : Frame (ModSh.Sub.inclusion h) n l)
    (B : Basis (Fin l) ((HolSheaf Y.ratPt) x) (subquotient h x))
    (hB : ∀ t, B t = A.column t x) (w : (S.prolong Q).mod x) :
    (∑ t, fibreEval x (B.repr (project h x w) t) • stepEval S i Q x (A.v t x)) -
      stepEval S i Q x w ∈ stepImage S i P x := by
  let U := stepImage S i P x
  let g := gradeEval S i h x
  have hv (t) : U.mkQ (stepEval S i Q x (A.v t x)) = g (B t) := by rw [hB]; rfl
  apply (Submodule.Quotient.eq U).mp
  change U.mkQ (∑ t, _ • stepEval S i Q x (A.v t x)) = g (project h x w)
  rw [map_sum]
  simp only [map_smul,hv]
  have he := congrArg g (B.sum_repr (project h x w))
  simp only [map_sum,map_smulₛₗ] at he
  exact he

theorem residue_change (hi : x ∈ (S.chart i).U) (hj : x ∈ (S.chart j).U)
    (hx : x.val.support ∉ D) (h : S.prolong P ≤ S.prolong Q)
    (A : Frame (ModSh.Sub.inclusion h) n l) (A' : Frame (ModSh.Sub.inclusion h) m d)
    (B : Basis (Fin l) ((HolSheaf Y.ratPt) x) (subquotient h x))
    (hB : ∀ t, B t = A.column t x) (v : Fin d) :
    (∑ t, fibreEval x (B.repr (A'.column v x) t) • stepEval S i Q x (A.v t x)) -
      ((S.chart i).basis x).symm ((S.chart j).basis x (stepEval S j Q x (A'.v v x))) ∈
        stepImage S i P x := by
  have he : (S.chart i).basis x (stepEval S i Q x (A'.v v x)) =
      (S.chart j).basis x (stepEval S j Q x (A'.v v x)) :=
    chartEval_change S hi hj hx (A'.v v x).val
  rw [← he,LinearEquiv.symm_apply_apply]
  exact residue_expansion S i h A B hB (A'.v v x)

#print axioms chartEval_change
#print axioms residue_expansion
#print axioms residue_change
end Positive.Active.Deng.GradedFrame
end
