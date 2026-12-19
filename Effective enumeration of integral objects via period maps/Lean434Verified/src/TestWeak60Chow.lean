import TestSeven54Chow

/-! Chow refinement over an affine base without irreducibility. The graph
construction is the one in OAI.Deep.PBC.Chow. Noetherianity lets each chart
be enlarged to a dense affine chart; their finite intersection need not be affine. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000

namespace Q478.Weak60
variable {X S : Scheme.{0}}

theorem dense_affine_at [NoetherianSpace X] (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ Dense (U : Set X) := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨U,⟨ha,hu⟩,hm⟩ := WellFoundedGT.exists_maximal (inferInstance : WellFoundedGT X.Opens)
    {U : X.Opens | IsAffineOpen U ∧ x ∈ U} ⟨V,hV,hx⟩
  refine ⟨U,ha,hu,dense_iff_inter_open.mpr ?_⟩
  rintro A hA ⟨a,h⟩
  obtain ⟨W,hw,haw,hwa⟩ := exists_isAffineOpen_mem_and_subset (U := (⟨A,hA⟩ : X.Opens)) h
  by_contra hn
  have hdis : Disjoint U W := by
    rw [disjoint_iff_inf_le]
    intro y hy
    exact (hn ⟨y,hwa hy.2,hy.1⟩).elim
  have he : U ⊔ W ≤ U := hm ⟨ha.sup_of_disjoint hw hdis, Or.inl hu⟩ le_sup_left
  exact hn ⟨a,h,he (Or.inr haw)⟩

private theorem common_dense (U : X → X.Opens) (hd : ∀ i, Dense (U i : Set X))
    (s : Finset X) : Dense (⋂ i ∈ s, (U i : Set X)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    simpa only [Finset.set_biInter_insert] using (hd a).inter_of_isOpen_left ih (U a).isOpen

open private AlgebraicGeometry.BoxProjective.build from OAI.NumberTheory.Transcendence.Deep.PBC.Chow

theorem chow (f : X ⟶ S) [IsProper f] [IsAffine S] [AlgebraicGeometry.IsNoetherian X] :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (V : X.Opens) (g : V.toScheme ⟶ Y),
      Dense (V : Set X) ∧ IsPullback g (𝟙 _) z V.ι ∧ IsProjective (z ≫ f) := by
  choose W aff mem hd using fun x : X => dense_affine_at x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let U (i : s) := W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  let V : X.Opens := ⨅ i, U i
  have dv : Dense (V : Set X) := by
    rw [show V = ⨅ i, U i from rfl, Opens.coe_iInf]
    exact (common_dense W hd s).mono fun _ hx => Set.mem_iInter.mpr fun i =>
      Set.mem_iInter₂.mp hx i.val i.property
  obtain ⟨Y, z, g, hg, qc, sch, bz, bz'⟩ := AlgebraicGeometry.BoxProjective.build f U
    (fun i => aff _) cov V.ι (fun i => by rw [V.range_ι]; exact iInf_le U i)
  have := bz.isProper
  refine ⟨Y,z,V,g,dv,?_,bz'.isProjective⟩
  refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simpa) ?_
  refine @IsClosedImmersion.of_comp _ _ _ _ (pullback.snd _ _) ?_ inferInstance
  rw [pullback.lift_snd]
  infer_instance

#print axioms dense_affine_at
#print axioms chow
end Q478.Weak60
end
