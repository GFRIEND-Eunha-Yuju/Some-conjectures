import PositiveRETAffineTorsorPull
import PositiveRETSigmaPull

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_clopen_torsor (X : SchFT ℂ) {ι : Type} [Finite ι]
    (A : ι → SchFT ℂ) (j : ∀ i, A i ⟶ X)
    (hp : ∀ i, IsQuasiProjective (A i).π) (ha : ∀ i, IsAffine (A i).X)
    (hi : ∀ i, IrreducibleSpace (A i).X)
    (hn : ∀ i, ∀ x : (A i).X, IsDomain ((A i).X.Os x) ∧ IsIntegrallyClosed ((A i).X.Os x))
    (ho : ∀ i, IsOpenImmersion (j i).hom) (hcl : ∀ i, IsClosedImmersion (j i).hom)
    (cov : ∀ x : X.X, ∃ i, x ∈ Set.range (j i).hom)
    (dis : ∀ i k : ι, ∀ x : X.X, x ∈ Set.range (j i).hom → x ∈ Set.range (j k).hom → i = k)
    {E G : Type} [TopologicalSpace E] [T2Space E] [Group G] [Finite G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X) (e : E ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z := by
  let u : (Σ i, (A i).ratPt) → X.ratPt := fun z => (j z.1).pt z.2
  have bij : Function.Bijective u := by
    constructor
    · rintro ⟨i,x⟩ ⟨k,y⟩ hxy
      change (j i).pt x = (j k).pt y at hxy
      obtain rfl := dis i k ((j i).pt x).val.support
        (((j i).ratPt_mem_range _).mp ⟨x,rfl⟩)
        (((j k).ratPt_mem_range _).mp ⟨y,hxy.symm⟩)
      exact congrArg _ (((j i).isOpenEmbedding_pt _).injective hxy)
    · intro x
      obtain ⟨i,hx⟩ := cov x.val.support
      obtain ⟨z,hz⟩ := ((j i).ratPt_mem_range x).mpr hx
      exact ⟨⟨i,z⟩,hz⟩
  let d := (Equiv.ofBijective u bij).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun i => (j i).continuous_pt _)
    (isOpenMap_sigma.mpr fun i => ((j i).isOpenEmbedding_pt _).isOpenMap)
  obtain ⟨k,hk⟩ := ret_sigma_pull d f h.proper.continuous
  let P (i : ι) := {w : (A i).ratPt × E // (j i).pt w.1 = f w.2}
  obtain ⟨B,q,e,hq,het,he⟩ := resolveRETSigma
    (fun i (z : P i) => f z.val.2)
    (fun i => ret_affine_torsor_pull (A i) X (hn i) (j i) f h hf a hc h1 hm hover hfree htrans)
  refine ⟨B,q,k.symm.trans e,hq,het,fun z => ?_⟩
  change q.pt (e (k.symm z)) = f z
  rw [he]
  exact congrArg f ((hk (k.symm z)).symm.trans (k.apply_symm_apply z))

#print axioms ret_clopen_torsor
end Positive
