import IntegralRing

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Bridge434

universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

private theorem spec_surj {A B : CommRingCat.{u}} (f : Spec B ⟶ Spec A) :
    ∃ i : A ⟶ B, Spec.map i = f :=
  ⟨(Scheme.Spec.preimage (X := Opposite.op B) (Y := Opposite.op A) f).unop,
    Scheme.Spec.map_preimage f⟩

private theorem spec_inj {A B : CommRingCat.{u}} {a b : A ⟶ B}
    (h : Spec.map a = Spec.map b) : a = b := by
  have h' : a.op = b.op := Scheme.Spec.map_injective h
  exact congrArg Quiver.Hom.unop h'

theorem integral_llp_of_closed (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] [IsIntegrallyClosedIn R K] :
    IntegralLLP (Sp.map (algebraMap R K)) := by
  change IntegralLLP (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  apply IntegralLLP.mk
  intro Z i hi a ha
  letI : IsAffine Z := isAffine_of_isAffineHom i
  let e := Z.isoSpec
  obtain ⟨j, hj⟩ := spec_surj (e.inv ≫ i)
  obtain ⟨b, hb⟩ := spec_surj (a ≫ e.hom)
  have hj' : j.hom.IsIntegral := by
    apply IsIntegralHom.SpecMap_iff.mp
    rw [hj]
    infer_instance
  have hh : j ≫ b = CommRingCat.ofHom (algebraMap R K) := by
    apply spec_inj
    rw [Spec.map_comp, hb, hj, Category.assoc, Iso.hom_inv_id_assoc, ha]
  obtain ⟨g, hg, hg'⟩ := integral_ring j b hj' hh
  refine ⟨Spec.map g ≫ e.inv, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, hg, hb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rw [Category.assoc, ← hj, ← Spec.map_comp, hg', Spec.map_id]

theorem fraction_llp (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IntegralLLP (Sp.map (algebraMap R K)) := by
  letI : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := R) (K := K)).mp inferInstance
  exact integral_llp_of_closed R K

#print axioms fraction_llp
end Bridge434
