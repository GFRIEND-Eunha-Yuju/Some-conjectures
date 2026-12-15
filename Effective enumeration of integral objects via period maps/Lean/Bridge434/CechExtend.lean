import CechAtlas
import CechFaces
import CechDelta
import IntegralFraction

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

variable {S X A : Scheme.{u}} (D : Atlas S) (f : X ⟶ S) (a : A ⟶ S)

structure GenericDatum where
  obj : A ⟶ D.U
  over : obj ≫ D.p = a
  arrow : pullback f (base a) ⟶ D.R
  source : arrow ≫ D.s = pullback.snd f (base a) ≫ p1 a ≫ obj
  target : arrow ≫ D.t = pullback.snd f (base a) ≫ p2 a ≫ obj
  identity : restrictMap f (diag a) (diag_base a) ≫ arrow =
    pullback.snd f a ≫ obj ≫ D.unit
  cocycle : ∃ h, D.join (restrictMap f (p12 a) (p12_base a) ≫ arrow)
    (restrictMap f (p23 a) (p23_base a) ≫ arrow) h =
    restrictMap f (p13 a) (p13_base a) ≫ arrow

variable {D f a} [QuasiCompact f] [QuasiSeparated f] [Smooth a]

theorem extend_datum (hf : IntegralLLP f) (d : GenericDatum D f a) :
    ∃ e : Datum D a, e.obj = d.obj ∧ pullback.snd f (base a) ≫ e.arrow = d.arrow := by
  have ho : (p1 a ≫ d.obj) ≫ D.p = (p2 a ≫ d.obj) ≫ D.p := by
    rw [Category.assoc, Category.assoc, d.over, p1_base]
  obtain ⟨r, ⟨hr, hs, ht⟩, _⟩ := arrow_extend D.s D.t D.over
    (overlap_llp hf a a) _ _ ho d.arrow d.source d.target
  have hid : diag a ≫ r = d.obj ≫ D.unit := by
    apply arrow_unique D.s D.t D.over (hf.pullback_snd a)
    · rw [Category.assoc, hs, ← Category.assoc, diag_p1, Category.id_comp,
        Category.assoc, D.unit_s, Category.comp_id]
    · rw [Category.assoc, ht, ← Category.assoc, diag_p2, Category.id_comp,
        Category.assoc, D.unit_t, Category.comp_id]
    · have h := d.identity
      rw [← hr, restrictMap_snd_assoc] at h
      exact h
  refine ⟨⟨d.obj, d.over, r, hs, ht, hid, ?_⟩, rfl, hr⟩
  apply arrow_unique D.s D.t D.over (triple_overlap_llp hf a a a)
  · rw [Atlas.join_s, Category.assoc, Category.assoc, hs, p12_p1_assoc, p13_p1_assoc]
  · rw [Atlas.join_t, Category.assoc, Category.assoc, ht, p23_p2_assoc, p13_p2_assoc]
  · obtain ⟨h, hc⟩ := d.cocycle
    rw [D.pre_join]
    simp only [← hr, restrictMap_snd_assoc] at hc
    exact hc

end
end Bridge434.Cech
