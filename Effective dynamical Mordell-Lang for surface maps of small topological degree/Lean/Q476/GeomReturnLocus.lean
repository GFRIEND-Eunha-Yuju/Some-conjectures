import Q476.GeomPairFamily
import Q476.AlgoPossible
import Q476.AlgoWhole

/-! Return graphs as sets of geometric pairs of the actual input map.
A point in such a pair is required to admit all intermediate steps. -/

namespace Q476.GeomReturnLocus

open Algo GeomInverse GeomReturnGraph
open scoped Q476.Algo.Zariski

universe u
variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}

def pairs (a : Instance K d) (n : ℕ) (F : MvPolynomial (Fin d) K) :
    Set (NormalPoint (Closure.F K) d × NormalPoint (Closure.F K) d) :=
  {p | p.1 ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ∧
    partialIterate (projectiveStep a.geometricCharts) n p.1 = some p.2 ∧
    MvPolynomial.eval p.2.val (MvPolynomial.map (algebraMap K (Closure.F K)) F) = 0}

theorem stable (a : Instance K d) (n : ℕ) (F : MvPolynomial (Fin d) K)
    (x y : NormalPoint (Closure.F K) d) (h : (x,y) ∈ pairs a n F)
    (σ : Closure.F K ≃ₐ[K] Closure.F K) :
    (mapNormal σ.toRingEquiv.toRingHom x, mapNormal σ.toRingEquiv.toRingHom y) ∈
      pairs a n F := by
  refine ⟨(GeomGaloisPaths.holds σ a.surface x.val).mpr h.1,
    GeomGaloisPaths.run σ a.charts n x y h.2.1, ?_⟩
  have hy : MvPolynomial.eval y.val
      (MvPolynomial.map (algebraMap K (Closure.F K)) F) = 0 := h.2.2
  change MvPolynomial.eval (σ ∘ y.val)
    (MvPolynomial.map (algebraMap K (Closure.F K)) F) = 0
  rw [MvPolynomial.eval_map] at hy ⊢
  have he := MvPolynomial.comp_aeval_apply y.val σ.toAlgHom F
  exact he.symm.trans ((congrArg σ hy).trans (map_zero σ))

/-- Geometric component data and point coverage for all proper cuts. -/
def GraphCover (a : Instance K d) (k b : ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin d) K) (n : ℕ), F.IsHomogeneous n →
    (∃ x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface,
      MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K (Closure.F K)) F) ≠ 0) →
    ∃ (Δ t : ℕ) (C : Fin t → Component.{u,u,u} d Δ b (Closure.F K))
        (isolated : Set (NormalPoint (Closure.F K) d × NormalPoint (Closure.F K) d)),
      0 < Δ ∧ isolated.Finite ∧
      (∀ x y, (x,y) ∈ pairs a (k * length d Δ) F → (x,y) ∉ isolated →
        ∃ i z, (C i).x z = x.val ∧ (C i).y z = y.val) ∧
      ∀ i, GeomMasked.Separated (C i) (pairs a (k * length d Δ) F)

theorem family (a : Instance K d) (k b : ℕ) (hb : 1 ≤ b)
    (graph : GraphCover a k b) (F : MvPolynomial (Fin d) K) (n : ℕ)
    (hd : F.IsHomogeneous n)
    (proper : ∃ x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface,
      MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K (Closure.F K)) F) ≠ 0) :
    ∃ (D l r : ℕ) (Q : Fin r → GeomArithmeticBridge.Vector K d 1), 0 < l ∧
      (∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
        (Q i j) l ![b^(D+1)*D+1]) ∧
      ∀ x y, (x,y) ∈ pairs a (k * (D+1)) F → ∃ i,
        VectorCert.WorksMv (fun j => MvPolynomial.map (algebraMap K (Closure.F K)) (Q i j))
          ![x.val] y.val l 1 := by
  obtain ⟨Δ, t, C, isolated, hΔ, finite, cover, sep⟩ := graph F n hd proper
  obtain ⟨l,r,Q,hl,hQ,hw⟩ := GeomPairFamily.family C _ isolated finite
    cover sep (stable a (k * length d Δ) F) hb hΔ
  exact ⟨2*d*Δ,l,r,Q,hl,hQ,hw⟩

end Q476.GeomReturnLocus
