import TestProgram48
import TestOrbit49Compare

/-! # Reduced closed nodes in normal surfaces

A node need not be normal, nor pure dimensional. At a nonclosed point it
is either generically smooth or agrees locally with an entire component of
the ambient scheme. This gives isolated singularities on the node itself,
before normalization and without making any test on exceptional curves.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
namespace Positive.TheoremSix.Isolated.Normal51
variable {X Z : Scheme.{0}} {k : Type} [Field k] [PerfectField k]

/-- A strict generization in the node at an ambient point of codimension
at most one forces the node to contain an open neighbourhood in the ambient. -/
theorem open_at_chain [IsLocallyNoetherian X] (f : Z ⟶ X) [IsClosedImmersion f]
    (hn : nnNormal X) {x y : Z} (hxy : x < y) (hx : Order.coheight (f x) ≤ 1) :
    ∃ U : X.Opens, f x ∈ U ∧ IsIso (f ∣_ U) := by
  have sp := (Scheme.le_iff_specializes.mp hxy.le).map f.continuous
  have hlt : f x < f y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp)
    (fun e ↦ hxy.ne (f.isClosedEmbedding.injective ((Scheme.le_iff_specializes.mp e).antisymm sp).eq))
  have hmax : Order.coheight (f y) = 0 := by
    have h : Order.coheight (f y) + 1 ≤ 0 + 1 := by
      rw [zero_add]; exact (Order.coheight_add_one_le hlt).trans hx
    exact le_bot_iff.mp ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h)
  let C := irreducibleComponent (f y)
  have hC := irreducibleComponent_mem_irreducibleComponents (f y)
  have hc := Scheme.isClopen_component (X := X) (fun z ↦ (hn z).1) hC
  obtain ⟨g,hg⟩ := QuasiSober.sober hC.1 hc.isClosed
  have eq : f y = g := by
    have spg := hg.specializes mem_irreducibleComponent
    refine Specializes.antisymm ?_ spg |>.eq
    by_contra no
    have lt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr spg)
      (fun le ↦ no (Scheme.le_iff_specializes.mp le))
    have h := Order.coheight_add_one_le lt
    rw [hmax] at h
    exact (by simp : ¬ Order.coheight g + 1 ≤ 0) h
  subst g
  have sub : C ⊆ range f := by
    rw [show C = closure {f y} from (isGenericPoint_def.mp hg).symm]
    exact closure_minimal (singleton_subset_iff.mpr (mem_range_self _)) f.isClosedEmbedding.isClosed_range
  let U : X.Opens := ⟨C,hc.isOpen⟩
  refine ⟨U,(isGenericPoint_def.mp hg).subset (specializes_iff_mem_closure.mp sp),?_⟩
  have : AlgebraicGeometry.IsReduced X := by
    refine @isReduced_of_isReduced_stalk _ fun z ↦ ?_
    have : IsDomain (X.presheaf.stalk z) := (hn z).1
    infer_instance
  have : Surjective (f ∣_ U) := by
    constructor
    intro u
    obtain ⟨v,hv⟩ := sub u.property
    refine ⟨⟨v,show f v ∈ U by rw [hv]; exact u.property⟩,?_⟩
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,morphismRestrict_ι,Scheme.Hom.comp_apply]
    exact hv
  exact isIso_of_isClosedImmersion_of_surjective _

omit [PerfectField k] in
private theorem same_open {u v : Z ⟶ Sp k} [LocallyOfFinitePresentation u]
    [LocallyOfFinitePresentation v] (h : u = v) : u.smoothLocus = v.smoothLocus := by
  subst v; rfl

/-- A reduced closed subscheme of a normal surface is regular at every
nonclosed point. The assertion is also valid at a nonclosed crossing of
putative curve branches: such a crossing is ruled out, not assumed away. -/
theorem singular_closed (π : X ⟶ Sp k) [LocallyOfFiniteType π] [QuasiCompact π] (f : Z ⟶ X)
    [IsClosedImmersion f] [AlgebraicGeometry.IsReduced Z] (hn : nnNormal X)
    (hd : topologicalKrullDim X ≤ 2) (x : Z) (hx : x ∉ (f ≫ π).smoothLocus) :
    IsClosed ({x} : Set Z) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  apply isClosed_of_closure_subset
  intro w hw
  by_contra ne
  have sp := (specializes_iff_mem_closure.mpr hw).map f.continuous
  have hlt : f w < f x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp)
    (fun e ↦ ne (f.isClosedEmbedding.injective ((Scheme.le_iff_specializes.mp e).antisymm sp).eq))
  have hdim : Order.coheight (f w) ≤ 2 := WithBot.coe_le_coe.mp
    ((Scheme.coheight_le_dim _).trans (by simpa using hd))
  have hc : Order.coheight (f x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le hlt).trans hdim)
  have hsm := Scheme.Hom.mem_smoothLocus.mpr
    (Q478.TheoremSeven.smooth_normal_codim_one π hn (f x) hc).formal
  let V := (f ≫ π).smoothLocus
  obtain ⟨C,hC,sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  obtain ⟨y,hy⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  obtain ⟨O,hO,neO,hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨z,hz,hzu⟩ := (f ≫ π).dense_smoothLocus_of_perfectField.inter_open_nonempty O hO neO
  have hyu : y ∈ V := (hy.specializes (hsub hz)).mem_open V.isOpen hzu
  have hxy : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
    (hy.specializes (sub (mem_singleton _)))) (fun le ↦ hx ((Scheme.le_iff_specializes.mp le).mem_open V.isOpen hyu))
  obtain ⟨U,hu,iso⟩ := open_at_chain f hn hxy hc
  let t : (f ⁻¹ᵁ U).toScheme := ⟨x,hu⟩
  have : t ∈ ((f ⁻¹ᵁ U).ι ≫ f) ⁻¹ᵁ π.smoothLocus := hsm
  rw [← morphismRestrict_ι,etale_smooth_preimage_of_perfectField,
    same_open (by rw [morphismRestrict_ι,Category.assoc] : ((f ∣_ U) ≫ U.ι) ≫ π = (f ⁻¹ᵁ U).ι ≫ f ≫ π),
    ← etale_smooth_preimage_of_perfectField] at this
  exact hx this

/-- The finite complement consists of *all* missing scheme points. -/
theorem node_isolated (π : X ⟶ Sp k) [LocallyOfFiniteType π] [QuasiCompact π] (f : Z ⟶ X)
    [IsClosedImmersion f] [AlgebraicGeometry.IsReduced Z] (hn : nnNormal X)
    (hd : topologicalKrullDim X ≤ 2) :
    ((f ≫ π).smoothLocus : Set Z)ᶜ.Finite ∧
      topologicalKrullDim ↥(((f ≫ π).smoothLocus : Set Z)ᶜ) ≤ 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ π)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  let T := ((f ≫ π).smoothLocus : Set Z)ᶜ
  have hc : IsClosed T := (f ≫ π).smoothLocus.isOpen.isClosed_compl
  have hf : T.Finite := by
    obtain ⟨C,hC,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
    rw [he]
    apply hC.sUnion
    intro W hW
    obtain ⟨x,hx⟩ := QuasiSober.sober (hir W hW) (hcl W hW)
    have hxT : x ∈ T := by rw [he]; exact Set.mem_sUnion_of_mem hx.mem hW
    rw [← show closure ({x} : Set Z) = W from hx, (singular_closed π f hn hd x hxT).closure_eq]
    exact Set.finite_singleton _
  have : JacobsonSpace T := JacobsonSpace.of_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
  have : Finite T := hf.to_subtype
  have := JacobsonSpace.discreteTopology (closedPoints T).toFinite
  exact ⟨hf,topologicalKrullDim_zero_of_discreteTopology T⟩

end Positive.TheoremSix.Isolated.Normal51
