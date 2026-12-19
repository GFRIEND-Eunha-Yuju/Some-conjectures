import Mathlib

/-!
A proper modification with dense inverse image of its isomorphism locus
has finite fibres in dimension at most one. No normality, integrality or
smoothness is required, and the source may be reducible.
-/
open TopologicalSpace AlgebraicGeometry CategoryTheory
namespace Positive.Modification

section Topology
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [T0Space X]

theorem finite_complement (dim : topologicalKrullDim X ≤ 1)
    {U : Set X} (ho : IsOpen U) (hd : Dense U) : Uᶜ.Finite := by
  obtain ⟨S,hf,hc,hi,hS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible ho.isClosed_compl
  rw [hS]
  apply hf.sUnion
  intro V hV
  let v : IrreducibleCloseds X := ⟨V,hi V hV,hc V hV⟩
  have hmin : IsMin v := by
    refine (Order.krullDim_le_one_iff.mp dim v).resolve_right ?_
    intro hm
    obtain ⟨Z,hZ,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V (hi V hV)
    let z : IrreducibleCloseds X := ⟨Z,hZ.1,isClosed_of_mem_irreducibleComponents Z hZ⟩
    have hzv : Z ⊆ V := hm (show v ≤ z from hsub)
    obtain ⟨o,hop,hne,hos⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
    obtain ⟨x,hxo,hxu⟩ := hd.inter_open_nonempty o hop hne
    have hvc : V ⊆ Uᶜ := hS.symm ▸ Set.subset_sUnion_of_mem hV
    exact hvc (hzv (hos hxo)) hxu
  have hpoint (x : X) (hx : x ∈ V) : closure {x} = V := by
    let c : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hc' : c ≤ v := closure_minimal (Set.singleton_subset_iff.mpr hx) (hc V hV)
    exact Set.Subset.antisymm (show closure {x} ⊆ V from hc') (hmin hc')
  suffices V.Subsingleton from this.finite
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((hpoint x hx).trans (hpoint y hy).symm)).eq
end Topology

variable {N Z : Scheme.{0}} (p : N ⟶ Z) (O : Z.Opens)

theorem injOn_of_iso [IsIso (p ∣_ O)] : Set.InjOn p (p ⁻¹' (O : Set Z)) := by
  intro x hx y hy he
  let x' : (p ⁻¹ᵁ O).toScheme := ⟨x,hx⟩
  let y' : (p ⁻¹ᵁ O).toScheme := ⟨y,hy⟩
  have h : (p ∣_ O) x' = (p ∣_ O) y' := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact he
  have eq : x' = y' := (p ∣_ O).isOpenEmbedding.injective h
  exact congrArg Subtype.val eq

theorem finite_of_curve [IsProper p] [IsIso (p ∣_ O)] [NoetherianSpace N]
    (dim : topologicalKrullDim N ≤ 1) (dense : Dense (p ⁻¹' (O : Set Z))) : IsFinite p := by
  have fin := finite_complement dim (O.isOpen.preimage p.continuous) dense
  have : LocallyQuasiFinite p := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro z
    by_cases hz : z ∈ O
    · suffices (p ⁻¹' {z}).Subsingleton from this.finite
      intro x hx y hy
      change p x = z at hx
      change p y = z at hy
      exact injOn_of_iso p O (show p x ∈ O from hx.symm ▸ hz)
        (show p y ∈ O from hy.symm ▸ hz) (hx.trans hy.symm)
    · apply fin.subset
      intro x hx
      change p x = z at hx
      change p x ∉ O
      rwa [hx]
  exact IsFinite.of_isProper_of_locallyQuasiFinite p

#print axioms finite_complement
#print axioms finite_of_curve
end Positive.Modification
