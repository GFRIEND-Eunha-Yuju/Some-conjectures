import Q474.Geometry.TorusTimeTest
import Q474.Geometry.OrbitCharacter
import Q474.Geometry.PrimeStratum

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace Q474.Geometry

variable {K α : Type} [Field K] [NumberField K] [Fintype α]

/-- The prime model is needed only in the existence proof. In the second
branch every coordinate is given by an explicit integral weight and the
selected coordinate has an infinite-order exponential base. -/
theorem prime_orbit_cases (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (hn : nodeRadical (torusPresentation K (Option α)) s ≠ ⊥)
    (hp : (nodeRadical (torusPresentation K (Option α)) s).IsPrime) :
    (∃ d b, timeTest s d b) ∨
    ∃ (W : Scheme.{0}) (_ : IsIntegral W)
      (i : W ⟶ Sp (AddMonoidAlgebra K (Option α → ℤ))),
      IsClosedImmersion i ∧ Set.range i ≠ Set.univ ∧
      RingHom.ker i.spFn = nodeRadical (torusPresentation K (Option α)) s ∧
      (∀ m, nodeHit (torusPresentation K (Option α))
        (fun n => torusEvaluation (orbitTuple g hg n)) s m ↔
        ∃ w : W.pt K, i.pt w = torusOrbit g hg m) ∧
      letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))).spFn.toAlgebra
      ∃ (r : ℕ) (e : minimalDifferenceLattice (genericEquations K
        (fun j => W.atGen (stratumUnits i j).val)) ≃ₗ[ℤ] (Fin r → ℤ)) (j : Fin r),
        let a := (e.symm (Pi.basisFun ℤ (Fin r) j)).val
        Function.Injective (fun m : ℕ => (∏ l, g l ^ a (some l)) ^ m) ∧
        ∀ (k : Fin r) (m : ℕ), 0 < m → ∀ z : W.pt K, i.pt z = torusOrbit g hg m →
          let w := (e.symm (Pi.basisFun ℤ (Fin r) k)).val
          z.eval (quotientUnits e (stratumUnits i) k).val =
            ((m : K) ^ (w none).toNat / (m : K) ^ (-w none).toNat) *
              (∏ l, g l ^ w (some l)) ^ m := by
  classical
  obtain ⟨W, hW, i, hc, hi, hk, hz⟩ :=
    prime_node_model (F := K) (torusPresentation K (Option α)) s hn hp
  letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))).spFn.toAlgebra
  let I := genericEquations K (fun j => W.atGen (stratumUnits i j).val)
  let r := Module.finrank ℤ (minimalDifferenceLattice I)
  let e := (Module.finBasis ℤ (minimalDifferenceLattice I)).equivFun
  let w := fun j => (e.symm (Pi.basisFun ℤ (Fin r) j)).val
  by_cases ht : ∀ j l, w j (some l) = 0
  · exact Or.inl (timeTest.complete i s hk hi e ht)
  push Not at ht
  obtain ⟨j, l, h⟩ := ht
  refine Or.inr ⟨W, hW, i, hc, hi, hk, hz (fun n => torusEvaluation (orbitTuple g hg n)),
    r, e, j, hind (fun t => w j (some t)) (fun he => h (congrFun he l)), ?_⟩
  intro k m hm z he
  obtain ⟨_, ht, hu⟩ := stratum_orbit_values i g hg m hm z he
  exact orbit_character_value (stratumUnits i) g (w k) m hm z ht hu

end Q474.Geometry
