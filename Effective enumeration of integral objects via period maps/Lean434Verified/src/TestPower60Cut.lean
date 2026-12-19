import TestPower60Krull
import TestPower60Stationary
import TestPower60Quotient

/-! # Iterated cuts retaining a fixed class at a prescribed point

The Artin–Rees bound is uniform in the multiplier outside the maximal ideal.
In particular the point does not drift when a new equation is added. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {A : Type} [CommRing A] [IsNoetherianRing A] {Z : Scheme.{0}} [IsNoetherian Z]
    (f : Z ⟶ Sp A) [IsProjective f] (I : Ideal A) (maxi : I.IsMaximal)
    (M : ModSh.{0,0,0} Z.𝒪) (hm : M.FP) (j : ℤ) (a : M.H j)
include hm maxi

theorem cut_one (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I)
    (s : A) (hs : s ∈ I) :
    ∃ (N : ModSh.{0,0,0} Z.𝒪) (_ : N.FP) (q : M.Hom N),
      (letI := N.scalar f.spSections; ∀ r : A, r • q.H j a = 0 → r ∈ I) ∧
      ∃ n : ℕ, s ^ n ∈ imageAnn f q := by
  let := M.scalar f.spSections
  have : Module.Finite A (M.H j) := (QC.finite_projective f hm).finite j
  obtain ⟨n,hn⟩ := escape I maxi a ha s hs
  obtain ⟨k,hk⟩ := stationary M hm (f.spSections s)
  let u := M.smulEnd (f.spSections (s ^ (n+k)))
  refine ⟨u.range.quotient, ModSh.FP.coker u hm.qc hm, u.range.mkQ, ?_, n+k, ann_cut f M _⟩
  let := u.range.quotient.scalar f.spSections
  intro r hr
  by_contra hri
  have he : u.range.mkQ.H j (r • a) = 0 := by rw [u.range.mkQ.H_smul f.spSections]; exact hr
  obtain ⟨b,hb⟩ := high_divisible f s n k (hk n) j (r • a) he
  exact hn r hri b hb

theorem cut_many (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I)
    (S : Finset A) (hs : ∀ s ∈ S, s ∈ I) :
    ∃ (N : ModSh.{0,0,0} Z.𝒪) (_ : N.FP) (q : M.Hom N),
      (letI := N.scalar f.spSections; ∀ r : A, r • q.H j a = 0 → r ∈ I) ∧
      ∀ s ∈ S, ∃ n : ℕ, s ^ n ∈ imageAnn f q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨M,hm,ModSh.Hom.id M,?_,by simp⟩
    simpa only [ModSh.Hom.id_H, AddMonoidHom.id_apply] using ha
  | @insert s S _ ih =>
    obtain ⟨N,hn,q,hq,hkill⟩ := ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
    obtain ⟨L,hl,p,hp,n,hnew⟩ := cut_one f I maxi N hn j (q.H j a) hq s (hs s (Finset.mem_insert_self ..))
    refine ⟨L,hl,p.comp q,?_,?_⟩
    · rw [ModSh.Hom.comp_H]; exact hp
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|hold
      · exact ⟨n,ann_right f q p hnew⟩
      · obtain ⟨m,hmem⟩ := hkill t hold
        exact ⟨m,ann_left f q p hmem⟩

#print axioms cut_one
#print axioms cut_many
end Q478.Power60
