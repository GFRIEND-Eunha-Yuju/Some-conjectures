import TestPower60GeneralCover
import TestPower60RamifyRoot
import TestTwist58Chi

/-! # Dividing arbitrary line bundles without extracting a root of a section

At each step the added hyperplanes are transverse to all prescribed labels.
The auxiliary linear system is A^(mn) * L; no positivity of L is needed.
Keeping the actual Cartesian square permits a step-by-step trace argument. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Limits Filter Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000

variable {X Y Z : Scheme.{0}} {ι : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {m : ℕ} {p : Y ⟶ X} {q : Z ⟶ Y}

/-- One auxiliary ramified cover. The old boundary is not ramified over
at its generic points, and its scheme-theoretic inverse images remain SNC. -/
def AuxStep (f : X ⟶ Sp ℂ) (D : ι → X.IdealSheafData) (m : ℕ) (p : Y ⟶ X) : Prop :=
  ∃ (α : Type) (_ : Finite α) (a : X ⟶ PSpace α) (r : Y ⟶ PSpace α),
    f.SNC (Sum.elim (Ramify.hyperplane a) D) ∧ IsPullback p r a (Fermat.power α m)

/-- An arbitrary line becomes divisible in the Picard group on a concrete
finite flat surjection, retaining the equation and the SNC structure. -/
theorem aux_divide [IsProjective f] (h : f.SNC D) (hm : 0 < m) (L : X.Line) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsFinite p ∧ Flat p ∧ Surjective p ∧
      IsProjective (p ≫ f) ∧ (p ≫ f).SNC (fun i ↦ (D i).comap p) ∧
      AuxStep f D m p ∧ ∃ M : Y.Line, (p.lineMap L).Isomorphic (M ^ m) := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isAmple f
  obtain ⟨d,_,ht⟩ := general_twisted_covers h (ha.pow hm) (fun _ : Unit ↦ L)
  obtain ⟨n,s,J,gen,st,snc⟩ := ht.exists
  let I : Fin (d+1) → X.IdealSheafData := fun i ↦ J ((),i)
  let w : Fin (d+1) ⊕ ι → (Unit × Fin (d+1)) ⊕ ι := Sum.map (fun i ↦ ((),i)) id
  have hw : Function.Injective w := by
    rintro (i|i) (j|j) <;> simp [w]
  have hh : f.SNC (Sum.elim I D) := by
    have eq : Sum.elim I D = Sum.elim J D ∘ w := by funext i; cases i <;> rfl
    rw [eq]; exact snc.restrict hw
  have hs (i x) : (I i).stalk x = Ideal.span {s ((),i) x} := (st ((),i)).1 x
  obtain ⟨Y,p,r,M,_,u,E,sq,hf,hl,hp,_,_,hu,_,_,_,hsnc,_⟩ :=
    Ramify.exists_root_cover hm (gen ()) hh hs
  have he : Ramify.hyperplane (gen ()).hom = I := funext fun i ↦ ext_stalk fun x ↦
    (Ramify.stalk_coords (gen ()).hasCoords i x).trans (hs i x).symm
  refine ⟨Y,p,hf,hl,hp,Q478.Twist58.projective f p,hsnc.restrict Sum.inr_injective,
    ⟨Fin (d+1),inferInstance,_,r,by rw [he]; exact hh,sq⟩,M / (p.lineMap A)^n,u,?_⟩
  change Y.principalLine u * p.lineMap L = _
  rw [div_pow,eq_div_iff_mul_eq',← hu]
  simp only [map_mul,map_pow]
  rw [← pow_mul, Nat.mul_comm n m, pow_mul]
  ac_rfl

#print axioms aux_divide
end Q478.Power60
