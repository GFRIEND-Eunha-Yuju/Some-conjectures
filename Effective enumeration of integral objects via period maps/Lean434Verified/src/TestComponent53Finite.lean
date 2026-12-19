import TestComponent53Join

/-! # Killing the arithmetic obstruction via finitely many local branches

The comparison is over the original field and places no restriction on the
singular locus of the node. We do not need a global action on a resolution.
Even the local matches on the arrow space are needed only above bad points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre Q478.Cover OAI.NumberTheory.Vojta.Geometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
    {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]

/-- A finite multiset of endomorphisms, permuted locally on the arrow space.
    The permutation may depend on the arrow, not on a resolution ideal. -/
def FiniteBranches (A : AtlasAction D a z) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Z ⟶ Z)), (∃ i, f i = 𝟙 Z) ∧
    (∀ i, IsIso (f i)) ∧ (∀ i, f i ≫ z = z) ∧
    ∀ r : (pullback D.t a : Scheme.{0}), pullback.snd D.t a r ∉ z.smoothLocus →
      ∃ V : (pullback D.t a : Scheme.{0}).Opens, r ∈ V ∧ ∃ σ : Equiv.Perm ι,
        ∀ i, V.ι ≫ A.act ≫ f i = V.ι ≫ pullback.snd D.t a ≫ f (σ i)

private theorem branch_cartier {I : Z.IdealSheafData}
    (c : (I.comap z.smoothLocus.ι).IsCartier) (f : Z ⟶ Z) [IsIso f] (hf : f ≫ z = z) :
    ((I.comap f).comap z.smoothLocus.ι).IsCartier := by
  have he : f ⁻¹ᵁ z.smoothLocus = z.smoothLocus := by
    have same {u v : Z ⟶ Sp K} [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation v]
        (h : u = v) : u.smoothLocus = v.smoothLocus := by subst v; rfl
    exact (Scheme.Hom.preimage_smoothLocus_eq f z).trans (same hf)
  have h := c.comap (f ∣_ z.smoothLocus)
  rw [← comap_comp,morphismRestrict_ι,comap_comp,he] at h
  exact h

private theorem branch_stalk {T : Scheme.{0}} {s t : T ⟶ Z} (I : Z.IdealSheafData)
    {ι : Type} [Fintype ι] (f : ι → (Z ⟶ Z)) (r : T) (V : T.Opens) (hr : r ∈ V)
    (σ : Equiv.Perm ι) (match' : ∀ i, V.ι ≫ s ≫ f i = V.ι ≫ t ≫ f (σ i)) :
    ((∏ i, I.comap (f i)).comap s).stalk r = ((∏ i, I.comap (f i)).comap t).stalk r := by
  have he : (((∏ i, I.comap (f i)).comap s).comap V.ι) =
      (((∏ i, I.comap (f i)).comap t).comap V.ι) := by
    simp only [comap_prod]
    rw [← Equiv.prod_comp σ (fun i ↦ ((I.comap (f i)).comap t).comap V.ι)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [← comap_comp,match' i]
  let v : V.toScheme := ⟨r,hr⟩
  have hs := congrArg (fun J : V.toScheme.IdealSheafData ↦ J.stalk v) he
  rw [stalk_comap _ V.ι v,stalk_comap _ V.ι v] at hs
  exact map_inj V.ι v hs

variable [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [IsAffine Z]

/-- An arbitrary smooth blowup is dominated, even when its centre does not
    have finite support. The normal equivariant model need not be smooth. -/
theorem FiniteBranches.dominates {A : AtlasAction D a z} (h : FiniteBranches A)
    {I : Z.IdealSheafData} (c : (I.comap z.smoothLocus.ι).IsCartier) :
    ∃ (L : ArithmeticStage A) (m : L.X ⟶ I.blowup), nnNormal L.X ∧ m ≫ I.π = L.p := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  obtain ⟨ι,fi,f,⟨i,hi⟩,iso,hbase,branch⟩ := h
  let J := ∏ j, I.comap (f j)
  have cj : (J.comap z.smoothLocus.ι).IsCartier := by
    unfold J; rw [comap_prod]
    exact isCartier_prod fun j _ ↦ branch_cartier c (f j) (hbase j)
  have d : I ∣ J := by
    have d' := Finset.dvd_prod_of_mem (fun j ↦ I.comap (f j)) (Finset.mem_univ i)
    rw [hi,comap_id] at d'
    exact d'
  obtain ⟨H,e⟩ := d
  have ch : (H.comap z.smoothLocus.ι).IsCartier := by
    rw [e,comap_mul] at cj
    exact c.of_mul cj
  apply (comparison_iff_product A c I.isBlowup_π).mpr
  refine ⟨H,ch,?_⟩
  rw [← e]
  intro x _ hx
  let q := actionPullbackMap D.t a J.π rfl
  have out : pullback.snd D.t a (q x) ∉ z.smoothLocus := by
    unfold q; rw [← Scheme.Hom.comp_apply,actionPullbackMap_snd]
    exact hx
  obtain ⟨V,hV,σ,hσ⟩ := branch (q x) out
  have he : (J.comap A.act).stalk (q x) = (J.comap (pullback.snd D.t a)).stalk (q x) :=
    branch_stalk I f (q x) V hV σ hσ
  have eq : (J.comap (q ≫ A.act)).stalk x = (J.comap (q ≫ pullback.snd D.t a)).stalk x := by
    rw [comap_comp,comap_comp,stalk_comap _ q x,stalk_comap _ q x,he]
  have cp : (J.comap (q ≫ pullback.snd D.t a)).IsCartier := by
    unfold q
    rw [actionPullbackMap_snd,comap_comp]
    exact J.isBlowup_π.isCartier.comap _
  obtain ⟨t,_,ht⟩ := cp.principal x
  exact ⟨t,eq.trans ht⟩

#print axioms FiniteBranches.dominates
end Positive.Whole.Split53
end
