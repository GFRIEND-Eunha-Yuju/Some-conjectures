import PositiveCoverEntry
import PositiveCoreEff

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 22000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

private theorem coverAll {X Y I : Type} [SACoord X] [Fintype I]
    {i : Y → X} {p : I → X → Prop} {q : I → Y → Prop}
    (h : ∀ j, Transfers i (p j) (q j)) :
    Transfers i (fun x => ∀ j, p j x) (fun y => ∀ j, q j y) := by
  classical
  have aux (s : Finset I) : SA ∅ (fun x => ∀ j ∈ s, p j x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
      exact SA.prop_const
    | @insert j s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (h j).1.and ih
  exact ⟨by simpa using aux Finset.univ,
    fun y hy => forall_congr' fun j => (h j).2 y hy⟩

private theorem coverNonzero {X Y I : Type} [SACoord X] [Fintype I] (i : Y → X) :
    Transfers (Transfers.extend (ι := I) i) (fun t => t.2 ≠ 0) (fun t => t.2 ≠ 0) := by
  have h (j : I) : Transfers (Transfers.extend (ι := I) i)
      (fun t => t.2 j = 0) (fun t => t.2 j = 0) :=
    ⟨(SA.self.snd.app j).eq SA.zero, fun _ _ =>
      map_eq_zero_iff _ (algebraMap qbar ℂ).injective⟩
  have nz {F : Type} [Zero F] (z : I → F) : z ≠ 0 ↔ ¬ ∀ j, z j = 0 := by
    exact not_congr ⟨fun e j => congrFun e j, fun e => funext e⟩
  simp only [nz]
  exact (coverAll h).neg

theorem cover_transfer {k r n m l : ℕ}
    (P : Projected.Code qbar (Fin k ⊕ Fin r))
    (H : Fin m → Projected.Code qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar) :
    coverFormula qbar P H C ↔ coverFormula ℂ P H C := by
  let ix : (Fin k → qbar) → Fin k → ℂ := fun x j => (x j : ℂ)
  let iw := Transfers.extend (ι := Fin m) ix
  let iy := Transfers.extend (ι := Fin r) iw
  let iu := Transfers.extend (ι := Fin n) iy
  let iv := Transfers.extend (ι := Fin n) iu
  let iL := Transfers.extend (ι := Fin l) iv
  have hp := Transfers.projected iy P (fun t => Sum.elim t.1.1 t.2)
    (fun t => Sum.elim t.1.1 t.2)
    (by
      apply SA.pi
      rintro (j|j)
      · exact SA.self.fst.fst.app j
      · exact SA.self.snd.app j)
    (by rintro t (j|j) <;> rfl)
  have hh (d : Fin m) := Transfers.projected iv (H d)
    (fun t => Sum.elim t.1.1.1.1 (Sum.elim t.1.1.2 (Sum.elim t.1.2 t.2)))
    (fun t => Sum.elim t.1.1.1.1 (Sum.elim t.1.1.2 (Sum.elim t.1.2 t.2)))
    (by
      apply SA.pi
      rintro (j|j|j|j)
      · exact SA.self.fst.fst.fst.fst.app j
      · exact SA.self.fst.fst.snd.app j
      · exact SA.self.fst.snd.app j
      · exact SA.self.snd.app j)
    (by rintro t (j|j|j|j) <;> rfl)
  have he (d : Fin m) (s : Bool) (j : Fin n) (a : Fin l) :=
    Transfers.coverEntry iL d s j a (C d s j a)
      (fun t => t.1.1.1.1.1) (fun t => t.1.1.1.1.2)
      (fun t => t.1.1.2) (fun t => t.1.2) (fun t => t.2)
      (fun t => t.1.1.1.1.1) (fun t => t.1.1.1.1.2)
      (fun t => t.1.1.2) (fun t => t.1.2) (fun t => t.2)
      SA.self.fst.fst.fst.fst.fst SA.self.fst.fst.fst.fst.snd
      SA.self.fst.fst.snd SA.self.fst.snd SA.self.snd
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hm (d : Fin m) := coverAll fun s => coverAll fun j => coverAll (he d s j)
  have hl (d : Fin m) := ((coverNonzero (I := Fin l) iv).conj (hm d)).ex
  have hv (d : Fin m) := ((hh d).conj (hl d)).ex.ex
  have hy (d : Fin m) := (hp.implication (hv d)).all
  have hw (d : Fin m) : Transfers iw (fun t => t.2 d ≠ 0) (fun t => t.2 d ≠ 0) :=
    ⟨((SA.self.snd.app d).eq SA.zero).not, fun _ _ =>
      not_congr (map_eq_zero_iff _ (algebraMap qbar ℂ).injective)⟩
  have ht := ((coverNonzero (I := Fin m) ix).conj
    (coverAll fun d => (hw d).implication (hy d))).ex
  symm
  exact (sa_forall ht.1).trans (forall_congr' fun x => ht.2 x (sa_tuple_const x))

#print axioms cover_transfer
end
end Positive

