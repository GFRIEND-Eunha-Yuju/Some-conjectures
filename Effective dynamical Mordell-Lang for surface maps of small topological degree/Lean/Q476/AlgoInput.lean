import Q476.AlgoOrbit
import Q476.AlgoEquations

/-! A finite atlas need only cover the orbit under consideration.
No condition is imposed on a chart away from the points reached from P. -/

namespace Q476.Algo

variable {X : Type*} {σ : Type*} {R : Type*} {d : ℕ} [CommSemiring R] [DecidableEq R]

structure AtlasOnOrbit (coords : X → σ → R) (decode : {v : Fin d → R // v ≠ 0} → X)
    (charts : List (Fin d → PolyExpr σ R)) (f : X → Option X) (P : X) : Prop where
  cover : ∀ i Q, partialIterate f i P = some Q →
    ∃ chart ∈ charts, chartValue chart (coords Q) ≠ 0
  agree : ∀ i Q, partialIterate f i P = some Q → ∀ chart ∈ charts,
    ∀ hn : chartValue chart (coords Q) ≠ 0,
      f Q = some (decode ⟨chartValue chart (coords Q), hn⟩)

variable (coords : X → σ → R) (decode : {v : Fin d → R // v ≠ 0} → X)
  (charts : List (Fin d → PolyExpr σ R)) (f : X → Option X) (P : X)

/-- Supply the cover and image identifications using polynomial evaluation. -/
theorem AtlasOnOrbit.of_polynomial
    (cover : ∀ i Q, partialIterate f i P = some Q →
      ∃ chart ∈ charts, ∃ j, MvPolynomial.eval (coords Q) (chart j).toMv ≠ 0)
    (agree : ∀ i Q, partialIterate f i P = some Q → ∀ chart ∈ charts,
      ∀ hn : (fun j => MvPolynomial.eval (coords Q) (chart j).toMv) ≠ 0,
        f Q = some (decode ⟨fun j => MvPolynomial.eval (coords Q) (chart j).toMv, hn⟩)) :
    AtlasOnOrbit coords decode charts f P := by
  constructor
  · intro i Q hQ
    obtain ⟨chart, hc, j, hj⟩ := cover i Q hQ
    exact ⟨chart, hc, fun hz => hj ((chartValue_eq_zero_iff chart (coords Q)).mp hz j)⟩
  · intro i Q hQ chart hc hn
    have heq : (fun j => MvPolynomial.eval (coords Q) (chart j).toMv) =
        chartValue chart (coords Q) := by
      funext j
      exact (PolyExpr.value_eq_eval (chart j) (coords Q)).symm
    have hne : (fun j => MvPolynomial.eval (coords Q) (chart j).toMv) ≠ 0 :=
      fun hz => hn (heq.symm.trans hz)
    have hv : (⟨fun j => MvPolynomial.eval (coords Q) (chart j).toMv, hne⟩ :
        {v : Fin d → R // v ≠ 0}) = ⟨chartValue chart (coords Q), hn⟩ := Subtype.ext heq
    exact (agree i Q hQ chart hc hne).trans (congrArg some (congrArg decode hv))

variable (h : OrbitDefined f P) (atlas : AtlasOnOrbit coords decode charts f P)

include h atlas

theorem atlasOrbit_next (i : ℕ) :
    atlasStep coords decode charts (orbitPoint f P h i) = some (orbitPoint f P h (i + 1)) := by
  apply atlasStep_correct
  · exact atlas.cover i _ (partialIterate_orbitPoint f P h i)
  · intro chart hc hn
    exact Option.some.inj
      ((atlas.agree i _ (partialIterate_orbitPoint f P h i) chart hc hn).symm.trans
        (orbitPoint_next f P h i))

theorem atlasOrbit_iterate (n : ℕ) :
    partialIterate (atlasStep coords decode charts) n P = partialIterate f n P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialIterate (atlasStep coords decode charts) (n + 1) P =
      partialIterate f (n + 1) P
    rw [partialIterate_add (atlasStep coords decode charts) n 1 P, ih,
      partialIterate_orbitPoint f P h n, partialIterate_orbitPoint f P h (n + 1)]
    change partialIterate (atlasStep coords decode charts) 1 (orbitPoint f P h n) =
      some (orbitPoint f P h (n + 1))
    rw [partialIterate_one]
    exact atlasOrbit_next coords decode charts f P h atlas n

theorem atlasOrbit_defined : OrbitDefined (atlasStep coords decode charts) P := by
  intro n
  rw [atlasOrbit_iterate coords decode charts f P h atlas n]
  exact h n

theorem atlasOrbit_point (n : ℕ) :
    orbitPoint (atlasStep coords decode charts) P (atlasOrbit_defined coords decode charts f P h atlas) n =
      orbitPoint f P h n := by
  apply Option.some.inj
  exact (partialIterate_orbitPoint _ _ (atlasOrbit_defined coords decode charts f P h atlas) n).symm.trans
    ((atlasOrbit_iterate coords decode charts f P h atlas n).trans
      (partialIterate_orbitPoint f P h n))

/-- The executable orbit and target test recover the original geometric question. -/
theorem atlasOrbit_hit_iff (inputs : List (PolyExpr σ R))
    (equations : List (MvPolynomial σ R)) (eqs : inputs.map PolyExpr.toMv = equations) (n : ℕ) :
    hit coords inputs
      (orbitPoint (atlasStep coords decode charts) P (atlasOrbit_defined coords decode charts f P h atlas) n) =
        true ↔ ∃ Q, partialIterate f n P = some Q ∧
          ∀ p ∈ equations, MvPolynomial.eval (coords Q) p = 0 := by
  rw [atlasOrbit_point coords decode charts f P h atlas n,
    hit_iff_of_map coords inputs equations eqs, partialIterate_orbitPoint f P h n]
  simp

end Q476.Algo
