import ZeroInputCode
import ZeroInputRep
import ZeroInputLift
import ZeroJoinValue

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {U : Type} [CommRing U] {k : ℕ}
def readPoly (l : Fin k → U) (d : ℕ) (c : Code) : MvPolynomial (Fin d) U :=
  MvPolynomial.map (eval₂Hom (algebraMap ℤ U) l) (unpack k d c)
def readJoin (l : Fin k → U) (d : ℕ) (c : Code) : MvPolynomial (Fin d ⊕ Fin d) U :=
  MvPolynomial.map (eval₂Hom (algebraMap ℤ U) l) (unpackSum k d c)

theorem can_read_poly :
    Can (ALL (U : Type) [CommRing U], INPUT k d : ℕ, ALL l : Fin k → U,
      letI := baseRep l
      getE (readPoly l d)) := by
  eff_intro U _ k d l
  letI := baseRep l
  eff_have h : getE (eval₂Hom (algebraMap ℤ U) l)
  · eff_apply can_base_eval U k l
  unfold readPoly
  eff

theorem can_read_join :
    Can (ALL (U : Type) [CommRing U], INPUT k d : ℕ, ALL l : Fin k → U,
      letI := baseRep l
      getE (readJoin l d)) := by
  eff_intro U _ k d l
  letI := baseRep l
  eff_have h : getE (eval₂Hom (algebraMap ℤ U) l)
  · eff_apply can_base_eval U k l
  unfold readJoin
  eff

theorem Chart.codes {S : Scheme.{0}} {D : Atlas S} {A B : Type}
    [CommRing A] [CommRing B] [Algebra U A] {d w : ℕ} (T : Chart D U A B d w k) :
    ∃ (f : Fin w → Code) (p : Fin d → Code) (q : Fin k → Code),
      (fun j => readPoly T.l d (f j)) = T.P.relation ∧
      T.JoinRep (fun j => readJoin T.l d (p j)) ∧
      T.SourceRep (fun j => readPoly T.l d (q j)) := by
  obtain ⟨p, hp⟩ := T.join_exists
  obtain ⟨q, hq⟩ := T.source_exists
  obtain ⟨rr, pp, qq, hr, hpp, hqq⟩ := T.input_lifts p q
  choose f hf using fun j => surjective_unpack k d (rr j)
  choose g hg using fun j => surjective_unpackSum k d (pp j)
  choose h hh using fun j => surjective_unpack k d (qq j)
  refine ⟨f, g, h, ?_, ?_, ?_⟩
  · simp only [readPoly, hf, hr]
  · simp only [readJoin, hg, hpp, hp]
  · simp only [readPoly, hh, hqq, hq]

#print axioms Chart.codes
#print axioms can_read_poly
#print axioms can_read_join
end
end ZeroJoin
