import Q474.Geometry.SolverCut
import Q474.ChartPacket

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ sp K)
local instance groundNumberDouble : NumberField (ground K) := NumberField.of_module_finite K _

def packetBound (D : X.IdealSheafData) {A : X.Modules}
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (contact : Solvers.Contact π D.support) (Q : Patch π) (a : K) (d : ℕ)
    (v : Poly × ℕ) : Prop :=
  0 < v.2 ∧ (Q.outside a v.1 : Set X).Nonempty ∧
    ∀ y : X.pt K, π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ Q.outside a v.1 → y.support ∉ D.support →
      H.height y ≤ contact.count (y.map (algebraMap K (ground K))) +
        normalizedLogDiscriminant (ground K) + (1 / (d : ℝ)) * G.height y + v.2

def doublePacketBound (B D : X.IdealSheafData) {A : X.Modules}
    (H₁ : Presentation (FixedRank.logCanonicalBundle π B))
    (H₂ : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (first : Homogeneous π B.support) (second : Homogeneous π D.support)
    (Q : Patch π) (a : K) (l d : ℕ) (v : Poly × Poly × ℕ) : Prop :=
  0 < v.2.2 ∧ ((Q.outside a v.1 : Set X) ∩ (Q.outside a v.2.1 : Set X)).Nonempty ∧
    ∀ y : X.pt K, π.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ ((Q.outside a v.1 : Set X) ∩ (Q.outside a v.2.1 : Set X)) →
      y.support ∉ B.support → y.support ∉ D.support →
      (l : ℝ) * H₁.height y + H₂.height y ≤
        (l : ℝ) * Contact.count (π := π) (D := B.support) (Sum.inr first)
          (y.map (algebraMap K (ground K))) +
        Contact.count (π := π) (D := D.support) (Sum.inr second)
          (y.map (algebraMap K (ground K))) +
        ((l : ℝ) + 1) * (normalizedLogDiscriminant (ground K) +
          (1 / (d : ℝ)) * G.height y) + v.2.2

variable [IsIntegral X] [Smooth π] [IsProjective π]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

set_option maxHeartbeats 2400000 in
theorem packet_bound
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (contact : Solvers.Contact π D.support)
    (Q : Patch π) (hp : (Q.U : Set X).Nonempty)
    (d : ℕ) (hd : 0 < d) (a : K) (e : Cut) (C : ℤ) (hC : 0 < C)
    (hs : (projectiveInput π D nc A line big H G contact Q hp
      (1 / (d : ℚ)) (by positivity)).Solved a e C) :
    packetBound π D H G contact Q a d (e.2,C.toNat) := by
  refine ⟨by change 0 < C.toNat; omega,?_⟩
  obtain ⟨p,hi,_,hne,hcorrect⟩ := hs
  change [Q][e.1]? = some p at hi
  have eq : p = Q := List.mem_singleton.mp (List.mem_of_getElem? hi)
  subst p
  constructor
  · change (Q.outside a e.2 : Set X)ᶜ ≠ Set.univ at hne
    exact Set.nonempty_iff_ne_empty.mpr (fun h => hne (by rw [h, Set.compl_empty]))
  intro y hy hq hD
  let x := groundPoint y hy
  have hx : supp (extendPoint x).val = y.support :=
    (rationalSupport x).trans (ground_support y hy)
  have hq' : supp (extendPoint x).val ∉ (Q.outside a e.2 : Set X)ᶜ := by
    rw [hx]
    exact fun h => h hq
  have hd' : supp (extendPoint x).val ∉ D.support := by rwa [hx]
  have h := (hcorrect (extendPoint x) hq'
    hd' (rationalField x) (rationalDegree x)).2
    ⟨(extendPoint x).val⟩ (Category.comp_id _)
  change H.height (Comparison.schemePoint (extendPoint x)) ≤
    contact.count (Comparison.schemePoint x) + normalizedLogDiscriminant (ground K) +
      (((1 / (d : ℚ)) : ℚ) : ℝ) * G.height (Comparison.schemePoint (extendPoint x)) +
        (C : ℝ) at h
  have hpt : (Comparison.schemePoint x).map (ground K).val.toRingHom =
      Comparison.schemePoint (extendPoint x) := rfl
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  rw [← hpt, Presentation.height_map, Presentation.height_map] at h
  change H.height (y.map (algebraMap K (ground K))) ≤
    contact.count (y.map (algebraMap K (ground K))) + normalizedLogDiscriminant (ground K) +
    (((1 / (d : ℚ)) : ℚ) : ℝ) * G.height (y.map (algebraMap K (ground K))) + (C : ℝ) at h
  rw [Presentation.height_map,Presentation.height_map] at h
  push_cast at h
  change H.height y ≤ _ + (C.toNat : ℝ)
  rw [show (C.toNat : ℝ) = C by exact_mod_cast Int.toNat_of_nonneg hC.le]
  exact h

theorem combine_packets (B D : X.IdealSheafData) {A : X.Modules}
    (H₁ : Presentation (FixedRank.logCanonicalBundle π B))
    (H₂ : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (first : Homogeneous π B.support) (second : Homogeneous π D.support)
    (Q : Patch π) (a : K) (l d : ℕ) (u v : Poly × ℕ)
    (hu : packetBound π B H₁ G (Sum.inr first) Q a d u)
    (hv : packetBound π D H₂ G (Sum.inr second) Q a d v) :
    doublePacketBound π B D H₁ H₂ G first second Q a l d (u.1,v.1,l*u.2+v.2) := by
  refine ⟨lt_of_lt_of_le hv.1 (Nat.le_add_left _ _),nonempty_preirreducible_inter
    (Q.outside a u.1).isOpen (Q.outside a v.1).isOpen hu.2.1 hv.2.1,?_⟩
  intro y hy hw hb hd
  have h₁ := hu.2.2 y hy hw.1 hb
  have h₂ := hv.2.2 y hy hw.2 hd
  dsimp only
  push_cast
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) l)]

end
end Q474.Geometry

