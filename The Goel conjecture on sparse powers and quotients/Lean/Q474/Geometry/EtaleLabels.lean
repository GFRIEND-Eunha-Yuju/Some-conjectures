import Q474.Geometry.StrictLabels

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry IsProjective.isProper
attribute [local effect] semi_strictLabels

variable {K : Type} [Field K] (Y : SchFT K) (J : Y.X.IdealSheafData)

def etaleLabels : Prop :=
  ∃ (n : ℕ) (P : Fin n → AP K) (g : ∀ i, (P i).obj ⟶ Y),
    (Set.univ : Set Y.X) ⊆ ⋃ i, Set.range (g i).hom ∧
    ∀ i, Etale (g i).hom ∧ strictLabels (P i).obj (J.comap (g i).hom)

set_option maxHeartbeats 2200000 in
theorem semi_etaleLabels :
    Can (EFIELD k, ESCH k X, INPUT D : X.X.IdealSheafData, semi (etaleLabels X D)) := by
  eff_intro' k X D
  unfold etaleLabels
  eff

theorem etaleLabels_sound (h : etaleLabels Y J) :
    NC Y.π J.support ∧ J = boundaryIdeal J.support := by
  obtain ⟨n,P,g,hcov,hs⟩ := h
  have hlocal (x : Y.X) : ∃ (i : Fin n), x ∈ Set.range (g i).hom :=
    Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  constructor
  · intro x
    obtain ⟨i,hi⟩ := hlocal x
    obtain ⟨he,hj⟩ := hs i
    refine ⟨_,(g i).hom,he,hi,?_⟩
    rw [(g i).over]
    have hk := ((strictLabels_iff _ _).mp hj).1
    rw [support_comap] at hk
    exact hk
  · apply ext_stalk
    intro x
    obtain ⟨i,y,rfl⟩ := hlocal x
    obtain ⟨he,hj⟩ := hs i
    apply ideal_map_injective (g i).hom y
    rw [← stalk_comap,← stalk_comap,← boundaryIdeal_comap]
    have hk := ((strictLabels_iff _ _).mp hj).2
    rw [support_comap] at hk
    exact congrArg (fun I : (P i).obj.X.IdealSheafData => I.stalk y) hk

set_option maxHeartbeats 1600000 in
theorem local_etale_label (h : NC Y.π J.support) (he : J = boundaryIdeal J.support)
    (x : Y.X) :
    ∃ (P : AP K) (g : P.obj ⟶ Y), x ∈ Set.range g.hom ∧ Etale g.hom ∧
      strictLabels P.obj (J.comap g.hom) := by
  obtain ⟨Z,p,hp,⟨z,rfl⟩,hs⟩ := h x
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have : IsAffine U.toScheme := hU
  have : IsSFT (U.ι ≫ p ≫ Y.π) := {}
  let V : SchFT K := ⟨U.toScheme,U.ι ≫ p ≫ Y.π⟩
  have : IsAffine V.X := hU
  obtain ⟨P,⟨e⟩⟩ := AP.exists_iso V
  let q : V ⟶ Y := ⟨U.ι ≫ p,Category.assoc _ _ _⟩
  let g := e.inv ≫ q
  have het : Etale g.hom := by
    change Etale (e.inv.hom ≫ U.ι ≫ p)
    infer_instance
  refine ⟨P,g,?_,het,(strictLabels_iff _ _).mpr ⟨?_,?_⟩⟩
  · obtain ⟨y,hy⟩ := e.inv.hom.surjective (show V.X from ⟨z,hz⟩)
    exact ⟨y,show p (U.ι (e.inv.hom y)) = p z by rw [hy]; rfl⟩
  · rw [support_comap,← g.over]
    have h' := hs.precomp U.ι
    have h'' := h'.precomp e.inv.hom
    change SNC ((e.inv.hom ≫ U.ι ≫ p) ≫ Y.π)
      (e.inv.hom ⁻¹' U.ι ⁻¹' p ⁻¹' (J.support : Set Y.X))
    rw [Category.assoc,Category.assoc]
    exact h''
  · rw [support_comap]
    exact (congrArg (fun I : Y.X.IdealSheafData => I.comap g.hom) he).trans
      (boundaryIdeal_comap _ _).symm

theorem etaleLabels_complete (h : NC Y.π J.support) (he : J = boundaryIdeal J.support) :
    etaleLabels Y J := by
  classical
  choose P g hx ht hs using local_etale_label Y J h he
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Y.X => Set.range (g x).hom)
    (fun x => by have := ht x; exact (g x).hom.isOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↥s
  refine ⟨n,fun i => P (e.symm i).val,fun i => g (e.symm i).val,?_,
    fun i => ⟨ht _,hs _⟩⟩
  intro x hmem
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcov hmem)
  obtain ⟨hy,hxy⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨e ⟨y,hy⟩,?_⟩
  change x ∈ Set.range (g (e.symm (e ⟨y,hy⟩)).val).hom
  rw [e.symm_apply_apply]
  exact hxy

theorem semi_hasNormalCrossings :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      ESCH k X, INPUT D : X.X.IdealSheafData,
      ALL (_ : IsIntegral X.X) (_ : Smooth X.π) (_ : IsProjective X.π),
      semi (HasNormalCrossings D)) := by
  eff_intro' k X D hi hs hp
  eff_semi_via etaleLabels X D
  · eff_apply semi_etaleLabels k X D <;> eff
  · rw [normalCrossings_iff X.π D]
    exact ⟨etaleLabels_sound X D,fun h => etaleLabels_complete X D h.1 h.2⟩

end
end Q474.Geometry
