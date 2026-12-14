import Q476.GrowthPowerField
import Q476.AlgoAccepted
import Q476.AlgoEmbedding

/-! Projective input given by rational coordinate arrays. -/
namespace Q476.Growth.StructureTable

open Algo

variable {r d : ℕ} {t : StructureTable r} (h : t.Valid)

def initialPoint (P : Fin d → Fin r → ℚ) (hne : P ≠ 0) : NormalPoint (Value h) d :=
  decode ⟨fun i => (⟨P i⟩ : Value h), fun eq =>
    hne (funext fun i => congrArg Value.val (congrFun eq i))⟩

/-- All coefficients are rational tuples, including the initial homogeneous
    coordinates. The table supplies the field and its rational basis. -/
def solverInput (P : Fin d → Fin r → ℚ) (hne : P ≠ 0)
    (charts : List (Fin d → PolyExpr (Fin d) (Value h)))
    (homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (target : List (PolyExpr (Fin d) (Value h))) (surface : DNF (Fin d) (Value h)) :
    Algo.Instance (Value h) d :=
  ⟨rationalTable h, initialPoint h P hne, charts, homogeneous, target, surface⟩

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  (e : (Fin r → ℚ) ≃ₗ[ℚ] K) (hm : ∀ x y, e (t.mul x y) = e x * e y)

theorem initialPoint_map (P : Fin d → Fin r → ℚ) (hne : P ≠ 0)
    (nonzero : (fun i => e (P i)) ≠ 0) :
    mapNormal (realization h e hm).toRingHom (initialPoint h P hne) =
      decode ⟨fun i => e (P i), nonzero⟩ := by
  unfold initialPoint
  exact (decode_map _ _ _ (fun _ => rfl)).symm

/-- Any realization of the table gives the same hits, including the
    convention that an undefined iterate supplies no point. -/
theorem hits_realization (a : Algo.Instance (Value h) d) (n : ℕ) :
    (∃ Q, partialIterate (projectiveStep a.charts) n a.P = some Q ∧
      hit (fun p : NormalPoint (Value h) d => p.val) a.target Q = true) ↔
    ∃ Q, partialIterate
        (projectiveStep (a.charts.map (mapChart (realization h e hm).toRingHom))) n
        (mapNormal (realization h e hm).toRingHom a.P) = some Q ∧
      hit (fun p : NormalPoint K d => p.val)
        (a.target.map (PolyExpr.mapCoeffs (realization h e hm).toRingHom)) Q = true := by
  rw [partialIterate_map]
  cases partialIterate (projectiveStep a.charts) n a.P with
  | none => simp
  | some Q => simp [hit_mapNormal_iff]

end Q476.Growth.StructureTable
