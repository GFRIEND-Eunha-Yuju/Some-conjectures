import EtaleGeometric
import EtaleAtlas
import CechPrincipal
import CechEquivariant
import FrameFixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech.Datum.Frame

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem geometric_bijective {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω]
    (i : k →+* Ω) {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : A ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    (b : Spec (CommRingCat.of k) ⟶ S) :
    Function.Bijective (fun F : d.Frame b =>
      F.restrict (Spec.map (CommRingCat.ofHom i)) rfl) := by
  obtain ⟨_, hsurj, hflat⟩ := Bridge434.Cech.field_fpqc i
  refine ⟨restrict_injective _, ?_⟩
  let q := Spec.map (CommRingCat.ofHom i)
  obtain ⟨z, hz⟩ := Q478.External.etale_surjective_lift (K := k) a b
  let F : d.Frame b := d.canonicalFrame.restrict z hz
  intro G
  obtain ⟨r, ⟨hr, he⟩, _⟩ := G.principal (F.restrict q rfl)
  have ht : r ≫ D.t = q ≫ F.anchor :=
    (((F.restrict q rfl).canAct_iff r).mp hr).trans (F.anchor_pull q rfl)
  obtain ⟨s, ⟨hs, hq⟩, _⟩ := Q478.External.etale_geometric_lift i D.t F.anchor r ht
  subst r
  have ha : F.CanAct s := (F.canAct_iff s).mpr hs
  exact ⟨F.act s ha, (F.restrict_act q rfl s ha).trans he⟩

#print axioms geometric_bijective
end Bridge434.Cech.Datum.Frame
