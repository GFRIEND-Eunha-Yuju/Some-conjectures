import TestGrowth55Grid
import TestValFlag55
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.Order.Monoid.Prod

/-! Build a full residue grid along a flag of DVRs. Neither parameters nor
orders require a simultaneous choice of a birational model. -/
noncomputable section
namespace Positive.Active.Deng.Growth55
open IsLocalRing IsDiscreteValuationRing
set_option autoImplicit false
set_option maxHeartbeats 950000
variable (K F : Type) [Field K] [Field F] [Algebra K F]

def HasGrid (d : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
    (v : FlagOrder K F G), Nonempty (Grid v d)

/-- When the function field is algebraic over an algebraically closed
field, every leading term can be cancelled exactly. -/
theorem gridZero [IsAlgClosed K] (ht : Algebra.trdeg K F = 0) : HasGrid K F 0 := by
  have : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.mp ht
  have surj : Function.Surjective (algebraMap K F) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  let v : FlagOrder K F ℤ := {
    ord := fun _ ↦ 0
    mul := fun _ _ ↦ (zero_add _).symm
    scal := fun _ ↦ rfl
    add := fun _ _ h ↦ (lt_irrefl (0 : ℤ) h).elim
    cancel := by
      intro x y _ hy _
      obtain ⟨c,hc⟩ := surj (x / y)
      exact ⟨c,Or.inl (by rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hy,sub_self])⟩ }
  exact ⟨ℤ,inferInstance,inferInstance,inferInstance,v,
    ⟨⟨0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩⟩⟩

variable {K F} {d : ℕ} {G : Type} [AddCommGroup G] [LinearOrder G]

private def extend (r : G →+ (Fin d → ℤ)) : (ℤ ×ₗ G) →+ (Fin (d+1) → ℤ) where
  toFun g := Fin.cons (ofLex g).1 (r (ofLex g).2)
  map_zero' := by
    change Fin.cons (0 : ℤ) (r 0) = (0 : Fin (d+1) → ℤ)
    funext i
    cases i using Fin.cases <;> simp
  map_add' a b := by
    change Fin.cons ((ofLex a).1 + (ofLex b).1) (r ((ofLex a).2 + (ofLex b).2)) =
      (Fin.cons (ofLex a).1 (r (ofLex a).2) : Fin (d+1) → ℤ) +
      Fin.cons (ofLex b).1 (r (ofLex b).2)
    funext i
    cases i using Fin.cases <;> simp

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra K R] [Algebra R F] [IsFractionRing R F] [IsScalarTower K R F]

/-- Lift each nonzero parameter to a unit, and prepend a uniformizer. -/
theorem gridStep (h : HasGrid K (ResidueField R) d) : HasGrid K F (d+1) := by
  obtain ⟨G,ag,lo,om,v,⟨b⟩⟩ := h
  obtain ⟨p,hp⟩ := exists_irreducible R
  choose u hu using fun i ↦ residue_surjective (R := R) (b.param i)
  have hn (i) : IsUnit (u i) := (residue_ne_zero_iff_isUnit _).mp (by rw [hu]; exact b.nz i)
  let x : Fin (d+1) → F := Fin.cons (algebraMap R F p) (fun i ↦ algebraMap R F (u i))
  refine ⟨ℤ ×ₗ G,inferInstance,inferInstance,inferInstance,v.dvr F hp,
    ⟨⟨extend b.read,x,?_,?_⟩⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [x] using (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hp.ne_zero
    | succ i => simpa [x] using ((hn i).map (algebraMap R F)).ne_zero
  · intro i j
    cases i using Fin.cases with
    | zero =>
      simp only [x,Fin.cons_zero,v.dvr_ord_uniformizer hp]
      cases j using Fin.cases <;> simp [extend,Ne.symm (Fin.succ_ne_zero _)]
    | succ i =>
      simp only [x,Fin.cons_succ,v.dvr_ord_of_isUnit hp (hn i),hu]
      cases j using Fin.cases <;> simp [extend,b.unit]

#print axioms gridZero
#print axioms gridStep
end Positive.Active.Deng.Growth55
