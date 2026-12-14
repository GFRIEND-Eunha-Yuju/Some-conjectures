import Q474.Counter.FiberSupport

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective Q474.Geometry Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K ι : Type} [Field K] [Fintype ι] {k m n : ℕ} {X Y : SchFT K}
local notation "T" => Sp (AddMonoidAlgebra K (Option ι → ℤ))

def LabelSupport (j : T ⟶ X.X) (q : Y ⟶ X) (D : Set Y.X)
    (p : AddMonoidAlgebra K (Option ι → ℤ)) : Prop :=
  ∀ (F : Type) [Field F] (z : (T).pt F) (y : Y.X.pt F),
    q.hom.pt y = j.pt z → y.support ∈ D → z.toRingHom p = 0

theorem labelSupport_iff (r : (Bool × Option ι) ≃ Fin k)
    (j : T ⟶ X.X) (hj : j ≫ X.π = Sp.map singleZeroRingHom) (q : Y ⟶ X)
    (D : Set Y.X) (p : AddMonoidAlgebra K (Option ι → ℤ)) :
    LabelSupport j q D p ↔ FiberSupport (orbitAP K r) (orbitInclusion r j hj) q D
      (MvPolynomial.rename r (torusPolynomial p)) := by
  constructor
  · intro h F _ z y hy hd
    rw [← orbitIso_eval,torusPresentation_polynomial]
    apply h F _ y _ hd
    rw [← Scheme.pt.pt_comp]
    exact hy
  · intro h F _ z y hy hd
    let x := (orbitIso K r).inv.pt z
    have hx : (orbitIso K r).hom.pt x = z := by
      unfold x
      rw [← Scheme.pt.pt_comp,Iso.inv_hom_id,Scheme.pt.pt_id]
    have hz := h F x y (by
      change q.hom.pt y = ((orbitIso K r).hom ≫ j).pt x
      rw [Scheme.pt.pt_comp,hx,hy]) hd
    rwa [← orbitIso_eval,torusPresentation_polynomial,hx] at hz

theorem labelSupport_pair (j : T ⟶ X.X) (q : Y ⟶ X) (A D : Set Y.X)
    (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) :
    (LabelSupport j q A 1 ∧ LabelSupport j q D (∏ i, p i)) ↔
    (∀ (F : Type) [Field F] (z : (T).pt F) (y : Y.X.pt F),
      q.hom.pt y = j.pt z → y.support ∉ A) ∧
    (∀ (F : Type) [Field F] (z : (T).pt F) (y : Y.X.pt F),
      q.hom.pt y = j.pt z → y.support ∈ D → ∃ i, z.toRingHom (p i) = 0) := by
  constructor
  · rintro ⟨ha,hd⟩
    constructor
    · intro F _ z y hy hm
      exact one_ne_zero ((map_one z.toRingHom).symm.trans (ha F z y hy hm))
    · intro F _ z y hy hm
      have hz := hd F z y hy hm
      rw [map_prod] at hz
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
      exact ⟨i,hi⟩
  · rintro ⟨ha,hd⟩
    constructor
    · exact fun F _ z y hy hm => (ha F z y hy hm).elim
    · intro F _ z y hy hm
      obtain ⟨i,hi⟩ := hd F z y hy hm
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem graph_label_support (j : T ⟶ X.X) [IsOpenImmersion j] (q : Y ⟶ X)
    {Z : Fin n → Scheme.{0}} (u : ∀ i, Z i ⟶ T)
    (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ))
    (hz : ∀ (F : Type) [Field F] (z : (T).pt F) (i : Fin n),
      z.support ∈ Set.range (u i) → z.toRingHom (p i) = 0) :
    LabelSupport j q (q.hom ⁻¹' (Set.range j)ᶜ) 1 ∧
    LabelSupport j q (q.hom ⁻¹' ((Set.range j)ᶜ ∪ ⋃ i, j '' Set.range (u i))) (∏ i, p i) ∧
    ∀ i, LabelSupport j q (q.hom ⁻¹' (j '' Set.range (u i))) (p i) := by
  have hpair := (labelSupport_pair j q (q.hom ⁻¹' (Set.range j)ᶜ)
    (q.hom ⁻¹' ((Set.range j)ᶜ ∪ ⋃ i, j '' Set.range (u i))) p).mpr
  have h := hpair ⟨fun _ _ z y hy => (graph_fiber_support j q.hom u z y hy).1, by
    intro F _ z y hy hd
    obtain ⟨i,hi⟩ := (graph_fiber_support j q.hom u z y hy).2 hd
    exact ⟨i,hz F z i hi⟩⟩
  refine ⟨h.1,h.2,?_⟩
  intro i F _ z y hy hd
  have he := congrArg Scheme.pt.support hy
  rw [Scheme.pt.support_pt,Scheme.pt.support_pt] at he
  obtain ⟨x,hx,hxz⟩ := hd
  apply hz F z i
  rw [← j.isOpenEmbedding.injective (hxz.trans he)]
  exact hx

set_option maxHeartbeats 3000000 in
theorem semi_label_support :
    Can (ALL (α F : Type) [Fintype α] [Field F] [ERep α] [ERep F],
      finData α ⟶ₑ enumField F ⟶ₑ ESCH F V,
      INPUT (k m : ℕ), ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : V ⟶ target (orbitShape b) (base (Sp F))) (J : V.X.IdealSheafData)
        (p : AddMonoidAlgebra F (Option α → ℤ)),
      ALL (j : Sp (AddMonoidAlgebra F (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp F))).X)
        (_ : j ≫ (target (orbitShape b) (base (Sp F))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option α) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra F (Option α → ℤ)))) a).val))),
      semi (LabelSupport j q J.support p)) := by
  eff_intro' α F V k m r b q J p j hj hc
  rw [labelSupport_iff r j hj]
  eff_have : getE (orbitShape b)
  · eff_apply orbitShape_data α m b <;> eff
  eff_have : getE (orbitAP F r)
  · eff_apply orbitAP_data F α k r <;> eff
  eff_apply semi_fiber_support F (target (orbitShape b) (base (Sp F))) V (orbitAP F r)
    (orbitInclusion r j hj) q J (MvPolynomial.rename r (torusPolynomial p))
  all_goals try eff
  · eff_apply orbitInclusion_data F α k m r b j hj hc <;> eff
  · eff_change getE (MvPolynomial.rename (fun i => r i) (torusPolynomial p))
    have hp : (∏ _ : Fin 1, p) = p := by simp
    rw [← hp]
    eff_apply effective_torus_product_poly α F 1 k (fun _ => p) (fun i => r i) <;> eff

set_option maxHeartbeats 3000000 in
theorem semi_torus_boundaries :
    Can (ALL (α F : Type) [Fintype α] [Field F] [ERep α] [ERep F],
      finData α ⟶ₑ enumField F ⟶ₑ ESCH F V,
      INPUT (k m : ℕ), ALL (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : V ⟶ target (orbitShape b) (base (Sp F))) (I J : V.X.IdealSheafData)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra F (Option α → ℤ)),
      ALL (j : Sp (AddMonoidAlgebra F (Option α → ℤ)) ⟶ (target (orbitShape b) (base (Sp F))).X)
        (_ : j ≫ (target (orbitShape b) (base (Sp F))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option α) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra F (Option α → ℤ)))) a).val))),
      semi (LabelSupport j q I.support 1 ∧ LabelSupport j q J.support (∏ i, p i))) := by
  eff_intro' α F V k m r b q I J n p j hj hc
  eff_apply can_semi_and
  · eff_apply semi_label_support α F V k m r b q I 1 j hj hc <;> eff
  · eff_intro _
    eff_apply semi_label_support α F V k m r b q J (∏ i, p i) j hj hc <;> eff

end
end Q474.Counter
