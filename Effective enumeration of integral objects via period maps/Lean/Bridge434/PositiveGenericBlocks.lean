import PositiveFixedVolume
import PositiveGenericKernel
import LiteralEval

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External
namespace Positive
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k}
  {α : k} {L : X.Line} {m : ℕ} {v : Fin m → X.Raw}

theorem guarded_generic_blocks (P : Patch π) [Nonempty P.U] (ps : List (List Poly))
    (hv : L.Generates v)
    (h : (rawGenerator hv).Realizes (𝟙 X) P α (guardedRecipe ps)) :
    (∃ p ∈ ps, ∃ q ∈ p, q.eval (π.spFn α) (P.coord X.ptFn) ≠ 0) ∧
    ∀ p ∈ ps, (∃ q ∈ p, q.eval (π.spFn α) (P.coord X.ptFn) ≠ 0) →
      ∃ a : X.Fn, a ≠ 0 ∧ p.map (fun q => q.eval (π.spFn α) (P.coord X.ptFn)) =
        List.ofFn (fun j => a * X.atGen (v j)) := by
  letI := π.spFn.toAlgebra
  have hη : genericPoint X ∈ P.U :=
    ((genericPoint_spec X).mem_open_set_iff P.U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty P.U))
  have hr := h X.ptFn
  simp only [Scheme.pt.pt_id] at hr
  obtain ⟨⟨ys,hys⟩,hall⟩ := hr π.pt_ptFn_sp (by rw [X.support_ptFn]; exact hη)
  constructor
  · obtain ⟨p,hp,hn,_⟩ := (guardedRecipe_eval _ _ _ _).mp hys
    exact ⟨p,hp,hn⟩
  · intro p hp hn
    have hm : p.map (fun q => q.eval (π.spFn α) (P.coord X.ptFn)) ∈
        (rawGenerator hv).valueLists X.ptFn :=
      hall ((guardedRecipe_eval ps _ _ _).mpr ⟨p,hp,hn,rfl⟩)
    rw [rawGenerator_valueLists_eq] at hm
    obtain ⟨a,ha⟩ := hm
    exact ⟨a.val,a.ne_zero,by simpa only [X.eval_ptFn] using ha⟩

theorem generic_blocks {c : VolumeInput} {e : ProjectiveEmbedding π}
    (h : VolumeInput.FixedValid c α e) (i : Fin e.n) (hi : patchIndex c.1 c.2.1 = i.val)
    [Nonempty (e.patch i).U] :
    ∃ (m : ℕ) (v : Fin m → X.Raw), (canonical π * pullLine e ^ c.2.2.1).Generates v ∧
      (∃ p ∈ c.2.2.2, ∃ q ∈ p, q.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0) ∧
      ∀ p ∈ c.2.2.2, (∃ q ∈ p, q.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0) →
        ∃ a : X.Fn, a ≠ 0 ∧
          p.map (fun q => q.eval (π.spFn α) ((e.patch i).coord X.ptFn)) =
            List.ofFn (fun j => a * X.atGen (v j)) := by
  obtain ⟨m,v,ps,he,_,_,hv,hr⟩ := h i hi
  refine ⟨m,v,hv,?_⟩
  rw [he]
  exact guarded_generic_blocks (e.patch i) _ hv hr

#print axioms generic_blocks
end Positive
