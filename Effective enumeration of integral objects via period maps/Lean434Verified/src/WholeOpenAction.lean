import WholePullInvariant
import WholeActionGroupoid

/-! # Restricting an atlas action to a saturated open and its complementary components -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole.AtlasAction
noncomputable section

variable {S B X P : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π) {H : X.Opens}

/-- The transport on the open has exactly the graph of the ambient action
on tests factoring through the open. Only the inclusion needs to be monic. -/
theorem carries_openTransport_iff (hH : A.Saturated H) {r : P ⟶ D.R}
    {x y : P ⟶ H.toScheme} :
    Carries (A.openTransport hH) r x y ↔ Carries A.act r (x ≫ H.ι) (y ≫ H.ι) := by
  have lift (e : r ≫ D.t = x ≫ H.ι ≫ a) :
      Carries A.act r (x ≫ H.ι) ((pullback.lift r x e ≫ A.openTransport hH) ≫ H.ι) := by
    have h := A.pre (A.openTransport_carries hH) (pullback.lift r x e)
    rw [pullback.lift_fst, pullback.lift_snd_assoc] at h
    rw [Category.assoc]
    exact h
  constructor
  · rintro ⟨e, rfl⟩
    exact lift e
  · intro h
    have e : r ≫ D.t = x ≫ H.ι ≫ a := by rw [← Category.assoc]; exact (A.ends h).1
    exact ⟨e, (cancel_mono H.ι).mp (A.unique (lift e) h)⟩

/-- The given action restricted to a saturated open, with its unit and cocycle. -/
def restrict (hH : A.Saturated H) : AtlasAction D (H.ι ≫ a) (H.ι ≫ π) where
  act := A.openTransport hH
  source := by simpa only [Category.assoc] using (A.ends (A.openTransport_carries hH)).2.1
  «over» := by simpa only [Category.assoc] using (A.ends (A.openTransport_carries hH)).2.2
  unit := by
    intro P x
    apply (A.carries_openTransport_iff hH).mpr
    simpa only [Category.assoc] using A.unit (x ≫ H.ι)
  cocycle := by
    intro P r s x y z e hxy hyz
    rw [A.carries_openTransport_iff hH] at hxy hyz ⊢
    exact A.cocycle e hxy hyz

theorem carries_restrict_iff (hH : A.Saturated H) {r : P ⟶ D.R}
    {x y : P ⟶ H.toScheme} :
    Carries (A.restrict hH).act r x y ↔ Carries A.act r (x ≫ H.ι) (y ≫ H.ι) :=
  A.carries_openTransport_iff hH

theorem restrict_equivariant (hH : A.Saturated H) : (A.restrict hH).Equivariant A H.ι := by
  intro P r x y h
  exact (A.carries_restrict_iff hH).mp h

variable {A}

/-- For a genuine complementary open, no groupoid laws are needed. -/
theorem Saturated.of_compl (hH : A.Saturated H) {K : X.Opens}
    (hK : (K : Set X) = (H : Set X)ᶜ) : A.Saturated K := by
  unfold Saturated at hH ⊢
  apply SetLike.ext
  intro z
  change A.act z ∈ (K : Set X) ↔ pullback.snd D.t a z ∈ (K : Set X)
  rw [hK]
  exact not_congr (SetLike.ext_iff.mp hH z)

/-- For an arbitrary saturated open the *interior* of its complement is
saturated as well: both endpoint maps are étale and hence open. -/
theorem Saturated.compl [GroupoidLaws D] (hH : A.Saturated H) : A.Saturated Hᶜ := by
  have := A.source_etale
  unfold Saturated at hH ⊢
  have e : A.act ⁻¹' (H : Set X) = pullback.snd D.t a ⁻¹' (H : Set X) :=
    Set.ext fun z ↦ SetLike.ext_iff.mp hH z
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage, Scheme.Hom.coe_preimage,
    TopologicalSpace.Opens.coe_compl_eq_interior_compl,
    A.act.isOpenMap.preimage_interior_eq_interior_preimage A.act.continuous,
    (pullback.snd D.t a).isOpenMap.preimage_interior_eq_interior_preimage
      (pullback.snd D.t a).continuous, Set.preimage_compl, Set.preimage_compl, e]

/-- In the clopen case the open complement contains every missing point. -/
theorem coe_compl_of_isClopen (hc : IsClopen (H : Set X)) :
    ((Hᶜ : X.Opens) : Set X) = (H : Set X)ᶜ := by
  rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, hc.isClosed.isOpen_compl.interior_eq]

theorem Saturated.compl_of_isClopen (hH : A.Saturated H) (hc : IsClopen (H : Set X)) :
    A.Saturated Hᶜ :=
  hH.of_compl (coe_compl_of_isClopen hc)

theorem finite_etale_compl (hc : IsClopen (H : Set X)) : IsFinite Hᶜ.ι ∧ Etale Hᶜ.ι := by
  have : IsClosedImmersion Hᶜ.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι, coe_compl_of_isClopen hc]
    exact H.isOpen.isClosed_compl)
  exact ⟨inferInstance, inferInstance⟩

/-- The missing summand for gluing: a finite étale inclusion with the restricted action. -/
theorem complement_data (A : AtlasAction D a π) (hH : A.Saturated H) (hc : IsClopen (H : Set X)) :
    ∃ K : X.Opens, (K : Set X) = (H : Set X)ᶜ ∧ A.Saturated K ∧ IsFinite K.ι ∧ Etale K.ι ∧
      ∃ C : AtlasAction D (K.ι ≫ a) (K.ι ≫ π), C.Equivariant A K.ι := by
  have hK := hH.compl_of_isClopen hc
  obtain ⟨hf, he⟩ := finite_etale_compl hc
  exact ⟨Hᶜ, coe_compl_of_isClopen hc, hK, hf, he, A.restrict hK, A.restrict_equivariant hK⟩

#print axioms carries_openTransport_iff
#print axioms restrict
#print axioms carries_restrict_iff
#print axioms restrict_equivariant
#print axioms Saturated.of_compl
#print axioms Saturated.compl
#print axioms coe_compl_of_isClopen
#print axioms Saturated.compl_of_isClopen
#print axioms finite_etale_compl
#print axioms complement_data

end
end Positive.Whole.AtlasAction
