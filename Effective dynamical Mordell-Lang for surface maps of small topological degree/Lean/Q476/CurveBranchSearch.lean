import Q476.CurveCheckedSearch
import Q476.CurveAffineCheck
import Q476.AlgoRealized

/-! Search the original branch equations. -/

namespace Q476.CurveBranchSearch

open Q476.Algo

variable {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  [CharZero L] [Encodable L] [IsAlgClosed L] {d s : ℕ}

structure Verifier (L : Type*) [Field L] [DecidableEq L] (d : ℕ) where
  check : List (Fin d → PolyExpr (Fin d) L) → ℕ → ℕ →
    DNF (Fin d) L → DNF (Fin d) L → NormalPoint L d → ℕ → ℕ → Bool
  safe : ∀ charts j r (C H : DNF (Fin d) L) (x p : ℕ → NormalPoint L d),
    (∀ n, DNF.Holds C (x n).val) →
    (∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1))) →
    (∀ n, partialIterate (projectiveStep charts) r (x n) = some (p n)) →
    ∀ m N, check charts j r C H (x 0) m N = true → ∀ n ≥ N, ¬ DNF.Holds H (p n).val

def affine [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (code : Lˣ → ℕ) (accurate : CurveAffineEscape.Accurate code)
    (c : L →+ ℚ) (hc : c 1 ≠ 0) : Verifier L d where
  check charts j r C H x := CurveAffineCheck.check charts j r C H x code c
  safe charts j r C H x p inside run project :=
    CurveAffineCheck.safe charts j r C H x p inside run project code accurate c hc

def Verifier.either (a b : Verifier L d) : Verifier L d where
  check charts j r C H x m N :=
    a.check charts j r C H x m N || b.check charts j r C H x m N
  safe charts j r C H x p inside run project m N ok := by
    simp only [Bool.or_eq_true] at ok
    rcases ok with ha | hb
    · exact a.safe charts j r C H x p inside run project m N ha
    · exact b.safe charts j r C H x p inside run project m N hb

def equations (φ : K →+* L) (target : List (PolyExpr (Fin d) K)) : DNF (Fin d) L :=
  [⟨target.map (PolyExpr.mapCoeffs φ), []⟩]

omit [CharZero L] [Encodable L] [IsAlgClosed L] in
theorem equations_iff (φ : K →+* L) (target : List (PolyExpr (Fin d) K))
    (P : NormalPoint K d) :
    DNF.Holds (equations φ target) (mapNormal φ P).val ↔
      hit (fun p : NormalPoint K d => p.val) target P = true := by
  rw [← hit_mapNormal_iff φ target P]
  simp [equations, DNF.Holds, Clause.Holds, hit, List.all_eq_true]

def Verifier.Complete (v : Verifier L d) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) : Prop :=
  CurveRelation.whole charts r C H ≠ true → ∀ x : ℕ → NormalPoint L d,
    Function.Injective x → DNF.Holds C (x 0).val →
    (∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1))) →
    ∃ m N, v.check charts j r C H (x 0) m N = true

variable [NumberField K]

def returns (a : ProjectiveInput K d) (legal : OrbitDefined (projectiveStep a.charts) a.P)
    (k : ℕ) (φ : K →+* L) (components : Fin s → DNF (Fin d) L) (v : Verifier L d)
    (complete : ∀ c j, 0 < j → (componentTests φ a.charts k components).positivePeriodic c j =
      true → ∀ r < j, v.Complete (a.charts.map (mapChart φ)) (k * j) (k * r)
        (components c) (equations φ a.target))
    (b : Fin k) :
    ReturnTests (a.suborbit legal k b.val) (hit a.atlas.coords a.atlas.target) := by
  let x := a.suborbit legal k b.val
  let charts := a.charts.map (mapChart φ)
  let H := equations φ a.target
  have path (n l : ℕ) :
      partialIterate (projectiveStep charts) (k * l) (mapNormal φ (x n)) =
        some (mapNormal φ (x (n + l))) := by
    rw [partialIterate_map]
    change (partialIterate (projectiveStep a.charts) (k * l)
      (orbitPoint _ _ legal (k * n + b.val))).map _ =
      some (mapNormal φ (orbitPoint _ _ legal (k * (n + l) + b.val)))
    rw [orbitPoint_iterate, Nat.mul_add, Nat.add_right_comm (k * n) b.val]
    rfl
  refine (componentTests φ a.charts k components).returns x _ ?_
  intro i j hj c member periodic
  let y := fun n : ℕ => mapNormal φ (x (i + j * n))
  have run (n : ℕ) : partialIterate (projectiveStep charts) (k * j) (y n) =
      some (y (n + 1)) := by
    unfold y
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact path _ _
  have inside (n : ℕ) : DNF.Holds (components c) (y n).val := by
    induction n with
    | zero =>
      simpa only [y, Nat.mul_zero, Nat.add_zero] using
        (onComponent_iff (components c) (mapNormal φ (x i))).mp member
    | succ n ih =>
      exact ((dominantReturn_iff (@polynomialDecision L _ _ _ _ _)
        (@polynomialDecision_iff L _ _ _ _ _) charts (k * j) (components c)).mp
          periodic).1 _ _ ih (run n)
  refine CurveCheckedData.searchData x (hit a.atlas.coords a.atlas.target) i j hj
    (partialIterate (projectiveStep a.charts) k)
    (fun n => orbitPoint_residue_next _ _ legal k b.val n)
    (fun r => CurveRelation.whole charts (k * r) (components c) H)
    (fun r => v.check charts (k * j) (k * r) (components c) H (y 0)) ?_ ?_ ?_
  · intro r _ all n
    apply (equations_iff φ a.target _).mp
    exact (CurveRelation.whole_iff charts _ _ H).mp all _ _ (inside n) (path _ r)
  · intro r _ m N passed n hn hitP
    exact v.safe charts (k * j) (k * r) (components c) H y
      (fun l => mapNormal φ (x (i + j * l + r))) inside run (fun _ => path _ r)
      m N passed n hn ((equations_iff φ a.target _).mpr hitP)
  · intro r hr notWhole injective
    exact complete c j hj periodic r hr notWhole y
      ((mapNormal_injective φ).comp injective) (inside 0) run

end Q476.CurveBranchSearch
