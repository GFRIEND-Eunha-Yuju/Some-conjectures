import TestFraction60Adjoint
import TestTorsion59Loss

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open CategoryTheory.Limits Q478.Torsion59

variable {A : Type} [CommRing A] {Z : Scheme.{0}} {f : Z ⟶ Sp A} {I : Ideal A}
    {H : Z.Line} {N : ModSh.{0,0,0} Z.𝒪} {i : ℕ}

/-- A concrete target for an injection theorem: multiplication by a nonzero
base function on positive cohomology of the adjoint line. -/
def Killed (f : Z ⟶ Sp A) (I : Ideal A) (H : Z.Line) (i : ℕ) : Prop :=
  letI := H.toMod.scalar f.spSections
  let q := (i : ℤ) + 1
  ∃ (r : A) (a : H.toMod.H q), r ≠ 0 ∧ r ∈ I ∧ a ≠ 0 ∧ r • a = 0 ∧
    (∀ s : A, s • a = 0 → s ∈ I) ∧
    ∀ (B : Type) [CommRing B] (σ : A →+* B), σ.Flat → I.map σ ≠ ⊤ →
      ((pullback.fst f (Sp.map σ)).map𝒪.unitMod H.toMod).H q a ≠ 0

/-- Transfer the *given* connecting class through the isomorphism; the
annihilator condition and the scalar killing it are preserved. -/
theorem killed_of_stable [CompactSpace Z] [QuasiSeparatedSpace Z]
    (e : H.toMod.Equiv N) (bad : Stable f I N i) : Killed f I H i := by
  let := N.scalar f.spSections
  let := H.toMod.scalar f.spSections
  obtain ⟨r,hr,mem,reg,b,ne,ann,_,_⟩ := bad
  let q := (i : ℤ) + 1
  let u := N.smulEnd (f.spSections r)
  let a := (exact_quotient u reg).conn (i := (i : ℤ)) rfl b
  have ha : r • a = 0 := by
    rw [← N.smulEnd_H f.spSections]
    exact ((exact_quotient u reg).les.left (i := (i : ℤ)) rfl a).mpr ⟨b,rfl⟩
  have bij := e.toHom.bijective_H (fun z ↦ (e z).bijective) q
  obtain ⟨c,hc⟩ := bij.2 a
  have nz : c ≠ 0 := by
    intro hz
    exact ne (hc.symm.trans (by rw [hz,map_zero]))
  have kill : r • c = 0 := by
    apply bij.1
    rw [e.toHom.H_smul f.spSections,hc,ha,map_zero]
  have ac (s : A) (hs : s • c = 0) : s ∈ I := by
    apply ann s
    change s • a = 0
    rw [← hc,← e.toHom.H_smul f.spSections,hs,map_zero]
  exact ⟨r,c,hr,mem,nz,kill,ac,fun _ _ σ flat hit ↦
    Q478.Persistence59.survives f H.qc q c I ac σ flat hit⟩

theorem Killed.not_injective (bad : Killed f I H i) :
    ∃ r : A, r ≠ 0 ∧ r ∈ I ∧
      ¬ Function.Injective ((H.toMod.smulEnd (f.spSections r)).H ((i : ℤ)+1)) := by
  let := H.toMod.scalar f.spSections
  obtain ⟨r,a,hr,mem,ne,kill,_,_⟩ := bad
  refine ⟨r,hr,mem,fun inj ↦ ne (inj ?_)⟩
  rw [H.toMod.smulEnd_H f.spSections,kill,map_zero]

#print axioms killed_of_stable
#print axioms Killed.not_injective
end Q478.Fraction60
