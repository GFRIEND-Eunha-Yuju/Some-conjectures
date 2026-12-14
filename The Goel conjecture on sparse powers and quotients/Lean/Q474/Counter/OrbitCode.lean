import Q474.Counter.TorusTail
import Q474.Geometry.StandardCode
import Q474.Geometry.TorusOpen

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective AddMonoidAlgebra
namespace Q474.Counter
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

def orbitVector {k h : ℕ} {R : Type} [CommRing R] (mask : Fin h → Option (Fin k))
    (w : Fin k → R) : Fin h → R := fun i => (mask i).elim 1 w

set_option maxHeartbeats 1800000 in
theorem coordinateMap_data :
    Can (EFIELD K, INPUT (P : AP K) (s : Shape) (mask : Fin s.n → Option (Fin P.n)),
      ALL (f : P.obj ⟶ target s (base (Sp K)))
      (_ : ∀ (A : Type) [CommRing A] [IsLocalRing A] (x : P.obj.X.pt A),
        normalized s ((vectorMap s (base (Sp K))).pt (f.hom.pt x))
          (orbitVector mask (P.atPt x))), getE f) := by
  eff_intro' K P s mask f hf
  eff_aux eff_apply introHom
  eff_intro' A ρ G x hx
  eff_apply introNames
  eff_intro b _
  eff_kvia ∃ w : Fin P.n → A, names w x ∧ ∃ v : Fin s.n → A,
    (∀ j, (∀ _ ∈ (if mask j = none then [()] else [] : List Unit), v j = 1) ∧
      ∀ i ∈ (mask j).toList, v j = w i) ∧
      agree s v (b ∘ Fin.natAdd (arity (base (Sp K))))
  · unfold agree
    eff
  · let a := orbitVector mask (P.atPt x)
    have ha : names (Fin.append (fun _ : Fin (arity (base (Sp K))) => (0 : A)) a)
        (f.hom.pt x) := by
      refine ⟨trivial,?_⟩
      erw [append_comp_right]
      exact hf A x
    let y := f.pt ⟨x,hx⟩
    have he (v : Fin s.n → A) :
        (∀ j, (∀ _ ∈ (if mask j = none then [()] else [] : List Unit), v j = 1) ∧
          ∀ i ∈ (mask j).toList, v j = P.atPt x i) ↔
          v = a := by
      constructor
      · intro h
        funext j
        cases hm : mask j with
        | none => simpa [a,orbitVector,hm,Option.elim_none] using (h j).1 () (by simp [hm])
        | some i => simpa [a,orbitVector,hm,Option.elim_some] using (h j).2 i (by simp [hm])
      · rintro rfl j
        cases hm : mask j <;> simp [a,orbitVector,hm,Option.elim_none,Option.elim_some]
    change (∃ w : Fin P.n → A, w = P.atPt x ∧ ∃ v : Fin s.n → A,
      (∀ j, (∀ _ ∈ (if mask j = none then [()] else [] : List Unit), v j = 1) ∧
        ∀ i ∈ (mask j).toList, v j = w i) ∧
        agree s v _) ↔ names b y.1
    rw [exists_eq_left]
    simp only [he,exists_eq_left]
    refine Iff.trans ?_ (shares_iff_of_names (x := y) ha)
    rw [shares_iff]
    erw [append_comp_right]
    exact (and_iff_right ⟨(proj s (base (Sp K))).pt y,trivial,trivial⟩).symm

variable {K α : Type} [Field K] [Fintype α] {k h : ℕ}
    (r : (Bool × Option α) ≃ Fin k) (b : Option (Option α) ≃ Fin h)
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

abbrev orbitShape : Shape := ⟨Option (Option α),h,b⟩

def orbitMask : Fin h → Option (Fin k) :=
  fun i => (b.symm i).map (fun a => r (true,a))

theorem orbit_normalized
    (j : T ⟶ (target (orbitShape b) (base (Sp K))).X)
    (hj : j ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
    (hc : PSpace.HasCoords (j ≫ prod.snd)
      (fun i : Option (Option α) => i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val)))
    (A : Type) [CommRing A] [IsLocalRing A] (x : (orbitAP K r).obj.X.pt A) :
    normalized (orbitShape b) ((vectorMap (orbitShape b) (base (Sp K))).pt
      ((orbitInclusion r j hj).hom.pt x)) (orbitVector (orbitMask r b) ((orbitAP K r).atPt x)) := by
  apply (rep_iff ..).mpr
  refine ⟨?_,b none,?_⟩
  swap
  · unfold orbitVector orbitMask
    erw [Equiv.symm_apply_apply] <;> rfl
  have hr := hc.rep ((orbitIso K r).hom.pt x)
  rw [Scheme.pt.pt_comp] at hr
  change PSpace.Rep ((vectorMap (orbitShape b) (base (Sp K))).pt (((orbitIso K r).hom ≫ j).pt x))
    (orbitVector (orbitMask r b) ((orbitAP K r).atPt x) ∘ b)
  rw [Scheme.pt.pt_comp]
  convert hr using 1 <;> try rfl
  funext i
  change orbitVector (orbitMask r b) ((orbitAP K r).atPt x) (b i) =
    ((orbitIso K r).hom.pt x).eval (i.elim 1 (fun a => (stratumUnits (𝟙 T) a).val))
  cases i with
  | none =>
    unfold orbitVector orbitMask
    rw [Equiv.symm_apply_apply]
    exact (map_one ((orbitIso K r).hom.pt x).eval).symm
  | some a =>
    simp only [orbitVector,orbitMask,Equiv.symm_apply_apply,Option.map_some,Option.elim_some]
    change (orbitAP K r).atPt x (r (true,a)) =
      ((orbitIso K r).hom.pt x).eval (Scheme.Hom.spCoord (𝟙 T) (single (Pi.basisFun ℤ (Option α) a) 1))
    rw [Scheme.Hom.eval_spCoord,Scheme.pt.pt_id,← torusPresentation_pos]
    change _ = ((Sp.map (orbitToAP K r)).pt x).toRingHom _
    rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.comp_apply,orbitToAP_X]
    rfl

theorem orbitMask_data :
    Can (ALL (ι : Type) [ERep ι], finData ι ⟶ₑ INPUT (n m : ℕ)
      (s : Bool × Option ι → Fin n) (c : Fin m → Option (Option ι)),
      getE (fun i => (c i).map (fun a => s (true,a)))) := by
  eff_intro' ι n m s c
  eff

theorem orbitShape_data :
    Can (ALL (ι : Type), INPUT n : ℕ, ALL (e : Option (Option ι) ≃ Fin n),
      getE (orbitShape e)) := by
  eff_intro' ι n e
  eff_rep
  eff_change getE n
  eff

set_option maxHeartbeats 1900000 in
theorem orbitInclusion_data :
    Can (EFIELD F, ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
      INPUT (n m : ℕ), ALL (s : (Bool × Option ι) ≃ Fin n) (c : Option (Option ι) ≃ Fin m),
      getE (fun i => s i) ⟶ₑ getE (fun i => s.symm i) ⟶ₑ getE (fun i => c.symm i) ⟶ₑ
      ALL (j : Sp (AddMonoidAlgebra F (Option ι → ℤ)) ⟶ (target (orbitShape c) (base (Sp F))).X)
        (hj : j ≫ (target (orbitShape c) (base (Sp F))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option ι) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra F (Option ι → ℤ)))) a).val))),
      getE (orbitInclusion s j hj)) := by
  eff_intro' F ι n m s c j hj hc
  eff_apply coordinateMap_data F (orbitAP F s) (orbitShape c) (orbitMask s c)
    (orbitInclusion s j hj) (orbit_normalized s c j hj hc)
  · eff
  · eff_apply orbitAP_data F ι n s <;> eff
  · eff_apply orbitShape_data ι m c <;> eff
  · unfold orbitMask
    eff_apply orbitMask_data ι n m (fun i => s i) (fun i => c.symm i) <;> eff

end
end Q474.Counter
