import Q474.Counter.OpenOrbit
import Q474.Geometry.AtlasHeightCodes

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
set_option synthInstance.maxSize 5000
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {k h : ℕ} {U Y : SchFT K}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

set_option maxHeartbeats 2500000 in
theorem orbit_error_height (b : Option (Option α) ≃ Fin h)
    (e : T ⟶ (target (orbitShape b) (base (Sp K))).X)
    (he : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
      i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val)))
    (q : Y ⟶ target (orbitShape b) (base (Sp K))) {A : Y.X.Modules} (G : Presentation A)
    (hG : ∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
      G.height y = projectiveHeight (fun i => y.eval ((coordMap q).rawMap (PSpace.X i))))
    (x : (T).pt K) (y : Y.X.pt K) (hy : q.hom.pt y = e.pt x) :
    G.height y = projectiveHeight (fun i : Option (Option α) =>
      i.elim 1 (fun z => x.toRingHom (single (Pi.basisFun ℤ (Option α) z) 1))) := by
  have hp : (coordMap q).pt y = (e ≫ prod.snd).pt x := by
    rw [coordMap,Scheme.pt.pt_comp,Scheme.pt.pt_comp,hy]
  let v := fun i : Option (Option α) => y.eval ((coordMap q).rawMap (PSpace.X i))
  have eq (i : Option (Option α)) :
      i.elim 1 (fun z => x.toRingHom (single (Pi.basisFun ℤ (Option α) z) 1)) =
        x.eval he.unit.val * v i := by
    unfold v
    rw [← Scheme.pt.eval_pt (coordMap q),hp,Scheme.pt.eval_pt (e ≫ prod.snd),← map_mul,
      he.unit_mul]
    cases i with
    | none => exact (map_one x.eval).symm
    | some z =>
      change x.toRingHom _ = x.eval (stratumUnits (𝟙 T) z).val
      rw [stratumUnits_eval,Scheme.pt.pt_id]
  rw [hG K y,funext eq]
  exact (projectiveHeight_mul (Set.finite_range v) (he.unit.isUnit.map x.eval).ne_zero).symm

set_option maxHeartbeats 2500000 in
theorem lifted_error_height (r : (Bool × Option α) ≃ Fin k) (t : U ⟶ (orbitAP K r).obj)
    (j : U ⟶ Y) (b : Option (Option α) ≃ Fin h)
    (e : T ⟶ (target (orbitShape b) (base (Sp K))).X)
    (he : PSpace.HasCoords (e ≫ prod.snd) (fun i : Option (Option α) =>
      i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val)))
    (q : Y ⟶ target (orbitShape b) (base (Sp K)))
    (hc : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e)
    {A : Y.X.Modules} (G : Presentation A)
    (hG : ∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
      G.height y = projectiveHeight (fun i => y.eval ((coordMap q).rawMap (PSpace.X i))))
    (x : (T).pt K) (u : U.X.pt K) (hu : (t.hom ≫ (orbitIso K r).hom).pt u = x) :
    G.height (j.hom.pt u) = projectiveHeight (fun i : Option (Option α) =>
      i.elim 1 (fun z => x.toRingHom (single (Pi.basisFun ℤ (Option α) z) 1))) := by
  apply orbit_error_height b e he q G hG x (j.hom.pt u)
  rw [← Scheme.pt.pt_comp,hc,Scheme.pt.pt_comp,hu]

end
end Q474.Counter
