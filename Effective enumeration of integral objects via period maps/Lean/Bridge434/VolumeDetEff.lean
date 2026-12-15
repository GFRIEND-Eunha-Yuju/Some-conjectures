import VolumeDetDefs
import OAI.NumberTheory.Transcendence.Eff.ListOps

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

abbrev BranchState := Poly × List (List Poly)

private theorem erase_expansion (l : List Poly) (i : ℕ) :
    l.eraseIdx i = l.take i ++ l.drop (i+1) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [ih]

theorem detBranch_computable : Computable detBranch := by
  let mul : Poly × Poly → Poly := fun z => polyMul z.1 z.2
  have hc : Computable mul := polyMul_computable
  have hm := eff_iff_computable.mpr hc
  have he : Computable (fun x : BranchState =>
      (List.range x.2.length).map fun j =>
        (mul (x.1, mul (detSign j, (x.2[0]?.getD [])[j]?.getD [])),
          x.2.tail.map (fun row => row.take j ++ row.drop (j+1)))) := by
    apply eff_iff_computable.mp
    unfold detSign
    eff
  exact he.of_eq fun x => by simp only [detBranch, erase_expansion, mul]

theorem detExpand_computable : Computable detExpand := by
  have hb := eff_iff_computable.mpr detBranch_computable
  apply eff_iff_computable.mp
  unfold detExpand
  eff

theorem detCode_computable : Computable₂ detCode := by
  have init : Computable (fun z : ℕ × List (List Poly) => [(detSign 0, z.2)]) :=
    (Primrec.list_cons.comp ((Primrec.const _).pair Primrec.snd) (Primrec.const [])).to_comp
  have step : Computable₂ (fun _ : ℕ × List (List Poly) =>
      fun t : ℕ × List BranchState => detExpand t.2) :=
    .mk (detExpand_computable.comp (Computable.snd.comp Computable.snd))
  have hi : Computable (fun z : ℕ × List (List Poly) =>
      (detExpand^[z.1]) [(detSign 0, z.2)]) := by
    refine (Computable.nat_rec Computable.fst init step).of_eq ?_
    rintro ⟨d, a⟩
    dsimp
    induction d with
    | zero => rfl
    | succ d ih => simp only [Function.iterate_succ_apply', ih]
  have hp : Primrec (fun l : List BranchState => l.flatMap Prod.fst) :=
    Primrec.id.list_flatMap (.mk (Primrec.fst.comp Primrec.snd))
  exact .mk (hp.to_comp.comp hi)

#print axioms detCode_computable

end Q478.External
