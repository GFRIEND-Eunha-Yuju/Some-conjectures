import Q474.Counter.OrbitRing
import Q474.TorusIsolation

open AlgebraicGeometry CategoryTheory Q474.Geometry AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
namespace Q474.Counter
noncomputable section
variable (K : Type) [Field K] {α : Type} [Fintype α] {k : ℕ}
    (r : (Bool × Option α) ≃ Fin k)

def orbitIso : (orbitAP K r).obj.X ≅ Sp (AddMonoidAlgebra K (Option α → ℤ)) where
  hom := Sp.map (orbitToAP K r)
  inv := Sp.map (orbitFromAP K r)
  hom_inv_id := by rw [← Sp.map_comp,orbitToAP_comp,Sp.map_id]; rfl
  inv_hom_id := by rw [← Sp.map_comp,orbitFromAP_comp,Sp.map_id]

theorem orbitIso_over :
    (orbitIso K r).hom ≫ Sp.map singleZeroRingHom = (orbitAP K r).obj.π := by
  change Sp.map (orbitToAP K r) ≫ Sp.map singleZeroRingHom = Sp.map (orbitAP K r).eqns.base
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (orbitToAP_C K r))

variable {K} {L : Type} [Field L]

theorem orbitIso_eval (z : (orbitAP K r).obj.X.pt L)
    (p : MvPolynomial (Bool × Option α) K) :
    ((orbitIso K r).hom.pt z).toRingHom (torusPresentation K (Option α) p) =
      (MvPolynomial.rename r p).eval₂ ((orbitAP K r).obj.π.pt z).toRingHom
        ((orbitAP K r).atPt z) := by
  change ((Sp.map (orbitToAP K r)).pt z).toRingHom _ = _
  rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.comp_apply,orbitToAP_eval]
  erw [MvPolynomial.eval₂_rename,← (orbitAP K r).hom_base]
  erw [MvPolynomial.eval₂_comp_left]
  rfl

variable [NumberField K] [NumberField L]

theorem orbitIso_orbit (e : K →+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (m : ℕ) (z : (orbitAP K r).obj.X.pt L)
    (hz : (orbitAP K r).obj.π.pt z = Sp.pt e)
    (ht : (orbitAP K r).atPt z = patchOrbit e g hg m ∘ r.symm) :
    (orbitIso K r).hom.pt z = (torusOrbit g hg m).map e := by
  suffices he : ((orbitIso K r).hom.pt z).toRingHom =
      ((torusOrbit g hg m).map e).toRingHom by
    rw [← Sp.pt_toRingHom ((orbitIso K r).hom.pt z),he,Sp.pt_toRingHom]
  apply RingHom.ext
  intro y
  obtain ⟨p,rfl⟩ := torusPresentation_surjective K (Option α) y
  rw [orbitIso_eval,hz,Sp.toRingHom_pt,ht]
  erw [MvPolynomial.eval₂_rename,
    torusOrbit,Sp.pt_map,Sp.toRingHom_pt,RingHom.comp_apply]
  have he : (patchOrbit e g hg m ∘ r.symm) ∘ r = patchOrbit e g hg m := by
    funext j
    simp
  erw [he,patchOrbit_eval]

theorem orbitIso_height (e : K →+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (m : ℕ) (hm : 0 < m) (S : Finset (Option α → ℤ)) :
    projectiveHeight (fun u : ↥S => (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m) =
      projectiveHeight (fun u : ↥S => (torusOrbit g hg m).toRingHom (single u.val 1)) := by
  obtain ⟨_,ht,hx⟩ := torus_coordinates g hg m hm
  simp only [torus_single_value,orbit_monomial _ g m hm _ ht hx]
  simpa only [map_mul,map_pow,map_zpow₀,map_natCast] using projectiveHeight_map e
    (fun u : ↥S => (m : K) ^ u.val none * (∏ j, g j ^ u.val (some j)) ^ m)

end
end Q474.Counter

