import TestTorsion59Point
import TestPersistence59Flat

/-! One obstruction at the specified point, with a common choice of class
before all flat changes of base. Its connecting class in positive degree
detects precisely the failure to lift through the square-zero thickening. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

/-- A nonlift whose obstruction is still visible after every flat map hitting
the point. In particular this does not assert proper base change for a closed
fibre, which need not be flat. -/
def Stable {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A) (I : Ideal A)
    (M : ModSh.{0,0,0} Z.𝒪) (i : ℕ) : Prop :=
  letI := M.scalar f.spSections
  ∃ r : A, r ≠ 0 ∧ r ∈ I ∧
    let u := M.smulEnd (f.spSections r)
    ∃ (reg : ∀ z, Function.Injective (u z)) (b : u.range.quotient.H i),
      let a := (exact_quotient u reg).conn (i := (i : ℤ)) rfl b
      a ≠ 0 ∧ (∀ s : A, s • a = 0 → s ∈ I) ∧
      (∀ c, (reduce u).H i c ≠ b) ∧
      (∀ (B : Type) [CommRing B] (σ : A →+* B), σ.Flat → I.map σ ≠ ⊤ →
        ((pullback.fst f (Sp.map σ)).map𝒪.unitMod M).H ((i : ℤ)+1) a ≠ 0)

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
  [IsProjective Y.morphism] [Smooth Y.variety.structural] (x : X.scheme)
  (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
  [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

theorem stable_of_point (D : WeilDivisor W.scheme) (i : ℕ)
    (h : AtPoint ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ)
      (X.scheme.toSpecΓ x).asIdeal (divMod W hw D) ((i : ℤ)+1)) :
    Stable ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (X.scheme.toSpecΓ x).asIdeal
      (divMod W hw D) i := by
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let M := divMod W hw D
  let := M.scalar f.spSections
  have : Smooth W.structural := by rw [hstruct]; infer_instance
  have hq : M.QC := fun z ↦ (line W hw D (smooth_equation W D) z).qcAt
  obtain ⟨a,ha,ann⟩ := h
  obtain ⟨r,hr,reg,det⟩ := detect_div Y W hw p hstruct D
  let u := M.smulEnd (f.spSections r)
  obtain ⟨ex,sur,_⟩ := det i
  obtain ⟨b,hb⟩ := sur a
  have kr : r • a = 0 := by
    rw [← M.smulEnd_H f.spSections]
    exact ((exact_quotient u reg).les.left (i := (i : ℤ)) rfl a).mpr ⟨b,hb⟩
  refine ⟨r,hr,ann r kr,reg,b,?_⟩
  dsimp only
  rw [hb]
  refine ⟨ha,ann,fun c hc ↦ ha (hb.symm.trans ((ex b).mpr ⟨c,hc⟩)),?_⟩
  intro B _ σ flat hit
  exact Q478.Persistence59.survives f hq _ a _ ann σ flat hit

/-- No choice of a new point, cover, or pair of divisors occurs here. -/
theorem stable_of_gap (hx : IsClosed ({x} : Set X.scheme))
    (D C : WeilDivisor Y.variety.scheme) (h : ∀ E, C E ≤ D E)
    (step : ∀ E : PrimeDivisor Y.variety.scheme,
      D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x))
    (hr : 0 < jumpRank W (lift p D) (lift p C))
    (hlt : jumpRank W (lift p D) (lift p C) < sheetDegree p) :
    let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
    let I := (X.scheme.toSpecΓ x).asIdeal
    ∃ i : ℕ, Stable f I (divMod W hw (lift p D)) i ∨ Stable f I (divMod W hw (lift p C)) i := by
  obtain ⟨_|i,hi,bad⟩ := cover_defect Y x hx D C h step W hw p hstruct hr hlt
  · exact False.elim (lt_irrefl 0 hi)
  let h' := fun F ↦ h (down p F)
  have step' (F : PrimeDivisor W.scheme) : lift p D F = lift p C F ∨
      (lift p D F = lift p C F + 1 ∧ (p ≫ Y.morphism) F.1 = x) := step (down p F)
  have k := point_end W hw (lift p D) (lift p C) h' (p ≫ Y.morphism) x step'
  have e := exact_wall W hw (lift p D) (lift p C) h'
  have hp := pinpoint _ _ e (point_max x hx) k _ bad
  exact ⟨i,hp.symm.imp (stable_of_point Y x W hw p hstruct _ i)
    (stable_of_point Y x W hw p hstruct _ i)⟩

#print axioms stable_of_point
#print axioms stable_of_gap
end Q478.Torsion59
