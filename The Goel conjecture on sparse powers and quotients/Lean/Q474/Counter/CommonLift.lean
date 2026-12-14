import Q474.Counter.LabelSupport

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective Q474.Geometry Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
set_option synthInstance.maxSize 4000
variable {K α : Type} [Field K] [Fintype α] {k : ℕ} {U Y : SchFT K}

def CommonLift (T : AP K) (t : U ⟶ T.obj) (j : U ⟶ Y) (V : Y.X.Opens)
    (f : MvPolynomial (Fin T.n) K) : Prop :=
  ∀ (F : Type) [Field F] (z : T.obj.X.pt F),
    f.eval₂ (T.obj.π.pt z).toRingHom (T.atPt z) ≠ 0 →
      ∃ u : U.X.pt F, t.hom.pt u = z ∧ (j.hom.pt u).support ∈ V

theorem commonLift_iff (T : AP K) (t : U ⟶ T.obj) (j : U ⟶ Y) (V : Y.X.Opens)
    (f : MvPolynomial (Fin T.n) K) [IsOpenImmersion t.hom] :
    CommonLift T t j V f ↔ EveryAC K fun _ _ _ ρ =>
      ∀ z : T.obj.pt (Sp.pt ρ), f.eval₂ ρ (T.atPt z.1) ≠ 0 →
        ∃ u : U.pt (Sp.pt ρ), t.pt u = z ∧ (j.pt u).1.support ∈ V := by
  constructor
  · intro h F _ _ ρ z hz
    obtain ⟨u,hu,hv⟩ := h F z.1 (by rw [z.2,Sp.toRingHom_pt]; exact hz)
    exact ⟨⟨u,by rw [← t.pt_over,hu,z.2]⟩,Subtype.ext hu,hv⟩
  · intro h F _ z hz
    let σ := algebraMap F (AlgebraicClosure F)
    obtain ⟨u,hu,hv⟩ := h (σ.comp (T.obj.π.pt z).toRingHom)
      ⟨z.map σ,by rw [Scheme.pt.pt_map,← Sp.pt_map,Sp.pt_toRingHom]⟩ (by
        change f.eval₂ (σ.comp (T.obj.π.pt z).toRingHom) (T.atPt (z.map σ)) ≠ 0
        rw [T.atPt_map,← MvPolynomial.eval₂_comp_left]
        exact fun he => hz (σ.injective (he.trans (map_zero σ).symm)))
    have he := congrArg Scheme.pt.support (show t.hom.pt u.1 = z.map σ from congrArg Subtype.val hu)
    rw [Scheme.pt.support_pt,Scheme.pt.support_map] at he
    obtain ⟨w,hw⟩ := (Scheme.pt.mem_range_pt_iff t.hom z).mpr ⟨u.1.support,he⟩
    refine ⟨w,hw,?_⟩
    have he' : t.hom u.1.support = t.hom w.support :=
      he.trans (by rw [← hw,Scheme.pt.support_pt])
    change (j.hom.pt u.1).support ∈ V at hv
    rw [Scheme.pt.support_pt,t.hom.isOpenEmbedding.injective he'] at hv
    rwa [Scheme.pt.support_pt]

set_option maxHeartbeats 2500000 in
theorem semi_common_lift :
    Can (EFIELD K, ESCH K U Y, INPUT (T : AP K) (t : U ⟶ T.obj) (j : U ⟶ Y)
      (V : Y.X.Opens) (f : MvPolynomial (Fin T.n) K), ALL (_ : IsOpenImmersion t.hom),
        semi (CommonLift T t j V f)) := by
  eff_intro' K U Y T t j V f ht
  rw [commonLift_iff]
  simp only [ne_eq,← or_iff_not_imp_left]
  eff

local notation "Torus" => Sp (AddMonoidAlgebra K (Option α → ℤ))

def LaurentLift (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (V : Y.X.Opens) (d : AddMonoidAlgebra K (Option α → ℤ)) : Prop :=
  ∀ (F : Type) [Field F] (z : (Torus).pt F), z.toRingHom d ≠ 0 →
    ∃ u : U.X.pt F, (t.hom ≫ (orbitIso K r).hom).pt u = z ∧ (j.hom.pt u).support ∈ V

theorem laurentLift_iff (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (V : Y.X.Opens) (d : AddMonoidAlgebra K (Option α → ℤ)) :
    LaurentLift r t j V d ↔ CommonLift (orbitAP K r) t j V
      (MvPolynomial.rename r (torusPolynomial d)) := by
  constructor
  · intro h F _ z hz
    rw [← orbitIso_eval,torusPresentation_polynomial] at hz
    obtain ⟨u,hu,hv⟩ := h F _ hz
    have he := congrArg (orbitIso K r).inv.pt hu
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,Category.assoc,Iso.hom_inv_id,
      Category.comp_id,Scheme.pt.pt_id] at he
    exact ⟨u,he,hv⟩
  · intro h F _ z hz
    obtain ⟨u,hu,hv⟩ := h F ((orbitIso K r).inv.pt z) (by
      rw [← orbitIso_eval,torusPresentation_polynomial,← Scheme.pt.pt_comp,
        Iso.inv_hom_id,Scheme.pt.pt_id]
      exact hz)
    exact ⟨u,by rw [Scheme.pt.pt_comp,hu,← Scheme.pt.pt_comp,Iso.inv_hom_id,Scheme.pt.pt_id],hv⟩

theorem exists_laurentLift (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (V : Y.X.Opens) [IsIntegral Y.X] [IsOpenImmersion t.hom]
    [IsOpenImmersion j.hom] (hu : Nonempty U.X) (hv : (V : Set Y.X).Nonempty) :
    ∃ d, d ≠ 0 ∧ LaurentLift r t j V d := by
  let g := t.hom ≫ (orbitIso K r).hom
  obtain ⟨x,⟨u,rfl⟩,hx⟩ := nonempty_preirreducible_inter
    j.hom.isOpenMap.isOpen_range V.isOpen (Set.range_nonempty _) hv
  have ho := g.isOpenMap _ (V.isOpen.preimage j.hom.continuous)
  obtain ⟨_,⟨d,rfl⟩,hd,hs⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := AddMonoidAlgebra K (Option α → ℤ))).exists_subset_of_mem_open
      (show g u ∈ g '' (j.hom ⁻¹' (V : Set Y.X)) from ⟨u,hx,rfl⟩) ho
  refine ⟨d,fun e => hd (e.symm ▸ (zero_mem (g u).asIdeal)),?_⟩
  intro F _ z hz
  have hmem : d ∉ z.support.asIdeal := by
    rw [Sp.support_asIdeal_field,RingHom.mem_ker]
    exact hz
  obtain ⟨a,ha,he⟩ := hs hmem
  obtain ⟨w,hw⟩ := (Scheme.pt.mem_range_pt_iff g z).mpr ⟨a,he⟩
  refine ⟨w,hw,?_⟩
  rw [← hw,Scheme.pt.support_pt] at he
  rw [Scheme.pt.support_pt,← g.isOpenEmbedding.injective he]
  exact ha

set_option maxHeartbeats 3500000 in
theorem effective_common_lift :
    Can (ALL (α K : Type) [Fintype α] [Field K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U Y,
      INPUT (k : ℕ), ALL (r : (Bool × Option α) ≃ Fin k),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ
      INPUT (t : U ⟶ (orbitAP K r).obj) (j : U ⟶ Y) (V : Y.X.Opens),
      ALL [IsIntegral Y.X] (_ : IsOpenImmersion t.hom) (_ : IsOpenImmersion j.hom)
        (_ : Nonempty U.X) (_ : (V : Set Y.X).Nonempty),
      FIND d : AddMonoidAlgebra K (Option α → ℤ), d ≠ 0 ∧ LaurentLift r t j V d) := by
  eff_intro' α K U Y k r t j V ht hj hu hv
  eff_search
  · exact exists_laurentLift r t j V hu hv
  · eff
  · eff_intro d
    eff_apply can_semi_and
    · eff_apply can_semi_of_decide
      eff
    · eff_intro _
      rw [laurentLift_iff]
      eff_have : getE (orbitAP K r)
      · eff_apply orbitAP_data K α k r <;> eff
      eff_apply semi_common_lift K U Y (orbitAP K r) t j V
        (MvPolynomial.rename r (torusPolynomial d)) ht
      all_goals try eff
      eff_change getE (MvPolynomial.rename (fun i => r i) (torusPolynomial d))
      have hp : (∏ _ : Fin 1, d) = d := by simp
      rw [← hp]
      eff_apply effective_torus_product_poly α K 1 k (fun _ => d) (fun i => r i) <;> eff

end
end Q474.Counter
