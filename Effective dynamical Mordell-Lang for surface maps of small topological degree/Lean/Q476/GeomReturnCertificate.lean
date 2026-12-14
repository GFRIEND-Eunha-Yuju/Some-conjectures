import Mathlib
import Q476.GeomInverse

/-! The same numerical input controls the graph certificates and the
selected residue subsequences. The finite exceptional pairs produced by
the component calculation are treated separately over the base field. -/

namespace Q476.GeomReturnCertificate

open Algo GeomInverse GeomArithmeticBridge GeomReturnGraph

variable {K L : Type*} [Field K] [NumberField K] [Field L]
    [DecidableEq K] [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
    {d : ℕ} [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]
    {T : Type*} [Fintype T]

theorem certificates (φ : K →+* L) (k b Δ m : ℕ) (hm : 0 < m)
    (P : GeomArithmeticBridge.Vector L d 2)
    (hP : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b,1])
    (C : T → Component d Δ b L)
    (isolated : Set ((Fin d → L) × (Fin d → L))) (finite : isolated.Finite) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (a : ProjectiveInput K d) (_ : a.b = b) (_ : a.degree = 2*d*Δ)
        (_ : A ≤ a.tripleCoeff) (_ : B ≤ a.pairCoeff)
        {s : ℕ} {components : Fin s → DNF (Fin d) L}
        (g : ComponentLoci φ a.charts k components),
        mapNormal φ a.P ∈ g.surface →
        (∀ p q, mapNormal φ p ∈ g.surface → projectiveStep a.charts p = some q →
          mapNormal φ q ∈ g.surface) →
        (∀ p, mapNormal φ p ∈ g.surface → a.atlas.numerical.exceptional p = true →
          ∃ c, DNF.Holds (components c) (mapNormal φ p).val) →
        (∀ p q r, mapNormal φ p ∈ g.surface →
          partialIterate (projectiveStep a.charts) k p = some q →
          partialIterate (projectiveStep a.charts) k q = some r →
          ¬ (a.atlas.numerical.exceptional p = true) →
          Detects φ (fun _ : Unit => P) (m * (4*b+2+1)) ![p.val,r.val] q.val) →
        (∀ p q, mapNormal φ p ∈ g.surface →
          partialIterate (projectiveStep a.charts) (k*(2*d*Δ+1)) p = some q →
          a.atlas.numerical.exceptional q = true →
          (φ ∘ p.val, φ ∘ q.val) ∈ isolated ∨
          ∃ t z, (C t).x z = φ ∘ p.val ∧ (C t).y z = φ ∘ q.val) →
        a.Certificates k g := by
  obtain ⟨l, Q, bad, hl, hQ, hbad, sub, valid⟩ :=
    common_certificate C isolated finite
  obtain ⟨A, B, hA, hB, result⟩ := GeomArithmeticBridge.certificates φ k b (2*d*Δ)
    m l hm hl (fun _ : Unit => P) Q (fun _ => hP) hQ bad hbad
  refine ⟨A, B, hA, hB, ?_⟩
  intro a hb hd htr hpa s components g start stable cover triple pairs
  refine result a hb hd htr hpa g start stable cover triple ?_
  intro p q hp hstep hit outside
  rcases pairs p q hp hstep hit with h | ⟨t, z, hx, hy⟩
  · exact (outside (sub h)).elim
  · apply detects_of_valid φ Q t
    rw [← hx, ← hy]
    exact valid t z (by rw [hx, hy]; exact outside)

end Q476.GeomReturnCertificate
