import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) [IsProper π] (L : X.Line)
-- Adapted from OAI.NumberTheory.Vojta.Geometry.Volume.trdeg.
include π in
theorem volume_trdeg :
    letI := π.spFn.toAlgebra; Algebra.trdeg K X.Fn = dim X := by
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

theorem big_of_independent_ratios (d : ℕ) (hd : 0 < d)
    (s : X.Raw) (hs : (L^d).Reg s) (hn : X.atGen s ≠ 0)
    (t : Fin (dim X) → X.Raw) (ht : ∀ i, (L^d).Reg (t i))
    (hi : letI := π.spFn.toAlgebra
          AlgebraicIndependent K (fun i => X.atGen (t i) / X.atGen s)) :
    Big L := by
  letI := π.spFn.toAlgebra
  let f (i : Fin (dim X)) := X.atGen (t i) / X.atGen s
  have hb : IsTranscendenceBasis K f :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite hi (by rw [volume_trdeg π]; simp)
  have hc (c : K) : algebraMap K X.Fn c ∈ ratioField L := by
    refine ⟨0,1,π.spCoord c,by rw [pow_zero]; exact reg_one _,?_,by simp,?_⟩
    · rw [pow_zero]
      exact fun x => X.regAt_𝒪.mpr (π.regAt_spCoord c x)
    · rw [map_one,mul_one]
      rfl
  let A : Subalgebra K X.Fn := { (ratioField L).toSubring with algebraMap_mem' := hc }
  have incl : Algebra.adjoin K (Set.range f) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨d,s,t i,hs,ht i,hn,(div_mul_cancel₀ _ hn).symm⟩
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  apply big_of_isAlgebraic ⟨d,hd,eff_iff_atGen.mpr ⟨s,hs,hn⟩⟩
  exact ⟨fun x => (hb.isAlgebraic.1 x).tower_top_of_subalgebra_le incl⟩

#print axioms big_of_independent_ratios
end Positive

