import Q476.GeomProjected
import Q476.AlgoPossible

/-! A single homogeneous equation contains the target and the bad
locus. Its zero set agrees with the full exceptional formula, including
the original input equations. -/

namespace Q476.GeomCut

open Algo GeomGaloisTriple GeomKernelHeight GeomLegalGraph
open scoped Q476.Algo.Zariski

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

theorem target_iff (Y : List (PolyExpr (Fin d) K)) (x : Fin d → L) :
    DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula Y [])) x ↔
    ∀ p ∈ Y, MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) p.toMv) = 0 := by
  simp [DNF.baseChange, exceptionFormula, DNF.Holds, Clause.Holds, Clause.baseChange,
    PolyExpr.value_eq_eval, PolyExpr.toMv_mapCoeffs]

theorem union_iff (Y : List (PolyExpr (Fin d) K)) (q : PolyExpr (Fin d) K)
    (x : Fin d → L) :
    DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula Y [[q]])) x ↔
    DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula Y [])) x ∨
      MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) q.toMv) = 0 := by
  simp [DNF.baseChange, exceptionFormula, DNF.Holds, Clause.Holds, Clause.baseChange,
    PolyExpr.value_eq_eval, PolyExpr.toMv_mapCoeffs]

theorem proper_product (S : Set (NormalPoint L d)) (irr : IsPreirreducible S)
    (F G : MvPolynomial (Fin d) K) {n m : ℕ}
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous m)
    (f : ∃ x ∈ S, MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K L) F) ≠ 0)
    (g : ∃ x ∈ S, MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K L) G) ≠ 0) :
    ∃ x ∈ S, MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K L) (F*G)) ≠ 0 := by
  have hF' : (MvPolynomial.map (algebraMap K L) F).IsHomogeneous n := by
    intro i hi
    rw [MvPolynomial.coeff_map] at hi
    exact hF (fun h => hi (by rw [h,map_zero]))
  have hG' : (MvPolynomial.map (algebraMap K L) G).IsHomogeneous m := by
    intro i hi
    rw [MvPolynomial.coeff_map] at hi
    exact hG (fun h => hi (by rw [h,map_zero]))
  obtain ⟨x,hx,hf,hg⟩ := irr _ _ (isOpen_homogeneous_ne hF') (isOpen_homogeneous_ne hG') f g
  refine ⟨x,hx,?_⟩
  rw [map_mul, map_mul]
  exact mul_ne_zero hf hg

variable [CharZero K] [DecidableEq L] [IsAlgClosure K L] {t : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)} {components : Fin t → DNF (Fin d) L}

theorem triple (g : ProjectiveLoci (charts.map (mapChart (algebraMap K L))) components)
    (S : DNF (Fin d) K)
    (surface : ∀ p, p ∈ g.surface ↔ DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val)
    (irr : IsPreirreducible g.surface)
    (Y : List (PolyExpr (Fin d) K))
    (hY : ∀ p ∈ Y, ∃ n, p.toMv.IsHomogeneous n)
    (proper : ∃ x : NormalPoint L d, x ∈ g.surface ∧
      ¬ DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula Y [])) x.val)
    (k m b : ℕ) (P : GeomArithmeticBridge.Vector L d 2)
    (degree : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b,1])
    (u : legal g k) (j₀ : Fin d) (hu : vector P (ends g k u) (middle g k u) j₀ ≠ 0)
    (cross : ∀ z : legal g k, ∀ i j,
      vector P (ends g k z) (middle g k z) i * middle g k z j ^ (m * (4*b+2+1)) =
      vector P (ends g k z) (middle g k z) j * middle g k z i ^ (m * (4*b+2+1))) :
    ∃ (Q : GeomArithmeticBridge.Vector K d 2) (q : PolyExpr (Fin d) K) (n : ℕ),
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (Q j) m ![b,1]) ∧
      q.toMv.IsHomogeneous n ∧
      (∃ x ∈ g.surface, MvPolynomial.eval x.val
        (MvPolynomial.map (algebraMap K L) q.toMv) ≠ 0) ∧
      (∀ x : Fin d → L,
        DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula Y [[q]])) x ↔
          MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) q.toMv) = 0) ∧
      ∀ x y z : NormalPoint L d, x ∈ g.surface →
        partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k x = some y →
        partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k y = some z →
        MvPolynomial.eval x.val (MvPolynomial.map (algebraMap K L) q.toMv) ≠ 0 →
        VectorCert.WorksMv (extend K L Q) ![x.val,z.val] y.val m (4*b+2) := by
  obtain ⟨Q,hQ,hn,hc⟩ := descend g S surface k m b P degree u j₀ hu cross
  obtain ⟨F,n,hF,huF,hzero⟩ := GeomProjected.equation g S surface k m b Q hQ u j₀ hn
  obtain ⟨w,hw,away⟩ := proper
  rw [target_iff] at away
  push Not at away
  obtain ⟨p,hp,hwp⟩ := away
  obtain ⟨r,hr⟩ := hY p hp
  obtain ⟨q,hq⟩ := PolyExpr.toMv_surjective (F * p.toMv)
  refine ⟨Q,q,n+r,hQ,by rw [hq]; exact hF.mul hr,?_,?_,?_⟩
  · rw [hq]
    exact proper_product g.surface irr F p.toMv hF hr
      ⟨u.val,u.property.1.1,huF⟩ ⟨w,hw,hwp⟩
  · intro x
    rw [union_iff, target_iff]
    refine ⟨?_, Or.inr⟩
    rintro (hy | hy)
    · rw [hq, map_mul, map_mul, hy p hp, mul_zero]
    · exact hy
  intro x y z hx hxy hyz outside
  obtain ⟨v,hv,h₀,h₁⟩ := GeomLegalDetection.realize g k x y z hx hxy hyz
  rw [← h₀, ← h₁]
  refine ⟨_, ?_, fun _ => rfl, hc v⟩
  intro vanish
  apply outside
  rw [hq, map_mul, map_mul, ← hv, hzero v vanish, zero_mul]

end Q476.GeomCut
