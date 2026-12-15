import CechFrameFixed

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open scoped Topology
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1800

variable {S A : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  [GroupoidLaws D] [Etale a] [Surjective a]

theorem frame_stabilizer_open (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Spec (CommRingCat.of qbar) ⟶ S) (F : d.Frame b)
    (hb : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b) :
    IsOpen {σ : GK K | F.restrict (Spec.map (CommRingCat.ofHom σ.val.toRingHom)) (hb σ) = F} := by
  let k := fun σ : GK K => Spec.map (CommRingCat.ofHom σ.val.toRingHom)
  have hm (τ σ : GK K) : k τ ≫ k σ = k (τ * σ) := by
    dsimp only [k]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x : 1
    rfl
  have hc (τ σ : GK K) : (F.restrict (k σ) (hb σ)).restrict (k τ) (hb τ) =
      F.restrict (k (τ * σ)) (hb (τ * σ)) := by
    rw [restrict_comp]
    congr 1
    exact hm τ σ
  apply isOpen_iff_mem_nhds.mpr
  intro σ hs
  change F.restrict (k σ) (hb σ) = F at hs
  have ht : Tendsto (fun t : GK K => t * σ⁻¹) (𝓝 σ) (𝓝 1) := by
    have hcont : Continuous (fun t : GK K => t * σ⁻¹) := continuous_id.mul continuous_const
    simpa only [mul_inv_cancel] using hcont.tendsto σ
  filter_upwards [ht.eventually (frame_eventually K b F (Eventually.of_forall hb))] with t he
  obtain ⟨_, he⟩ := he
  have h := hc (t * σ⁻¹) σ
  rw [hs] at h
  simp only [inv_mul_cancel_right] at h
  exact h.symm.trans he

#print axioms frame_stabilizer_open
end Bridge434.Cech.Datum.Frame

