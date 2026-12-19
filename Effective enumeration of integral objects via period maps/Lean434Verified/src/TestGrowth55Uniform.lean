import TestGrowth55Lift
import TestGrowth55Sections
import TestValPoint55
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension

/-! Uniform sharp growth on a proper integral variety over an algebraically
closed field of characteristic zero. No choice of a flag or parameters in
the public statement. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry Volume IsLocalRing
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000
variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K]

theorem grid_of_trdeg (F : Type) [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    {d : ℕ} (ht : Algebra.trdeg K F = d) : HasGrid K F d := by
  induction d generalizing F with
  | zero => exact gridZero K F (by simpa using ht)
  | succ d ih =>
    rw [Nat.cast_succ] at ht
    obtain ⟨R,cr,dom,dvr,a,b,frac,tower,fin,e⟩ := ValPoint55.exists_dvr K F ht
    exact gridStep (F := F) (R := R) (ih (ResidueField R) e)

variable {K} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp K) [IsProper π]

/-- The algebra structure is the one used by `Volume.sections`. -/
theorem functionGrid : letI := π.spFn.toAlgebra; HasGrid K X.Fn (dim X) := by
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  apply grid_of_trdeg
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := residue (X.Os x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ ↦ (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg,eq,Scheme.pt.pt_map,π.pt_ptFn_sp,
    Sp.pt_map,Sp.toRingHom_pt,RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (residue_surjective (R := X.Os x)),add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

/-- Exact growth with a single fixed correction. No projectivity, smoothness,
basepoint-freeness or bigness is imposed on L. -/
theorem uniform_growth {A : X.Line} (ha : Big A) :
    ∃ r : ℕ, 0 < r ∧ ∀ (L : X.Line) (k : ℕ), 0 < k →
      h0 π L * k ^ dim X ≤ h0 π ((L * A ^ r) ^ k) := by
  let := π.spFn.toAlgebra
  obtain ⟨G,ag,lo,ord,v,⟨b⟩⟩ := functionGrid π
  exact growth_of_grid π ha b

#print axioms grid_of_trdeg
#print axioms functionGrid
#print axioms uniform_growth
end Positive.Active.Deng.Growth55
