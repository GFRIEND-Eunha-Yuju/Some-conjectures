import Q474.Geometry.TorusStratum

/-! Actual ground-field points of the split torus. Index zero has the
auxiliary time coordinate one. The orbit identities are for positive indices. -/

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α]

private noncomputable def coordinateCharacter (x : α → Kˣ) :
    Multiplicative (α → ℤ) →* K where
  toFun u := ((pointOnWeights x u.toAdd).toMul : K)
  map_one' := by
    change ((pointOnWeights x 0).toMul : K) = 1
    rw [map_zero]
    rfl
  map_mul' u v := by
    change ((pointOnWeights x (u.toAdd + v.toAdd)).toMul : K) = _
    rw [map_add]
    rfl

noncomputable def torusEvaluation (x : α → Kˣ) :
    AddMonoidAlgebra K (α → ℤ) →+* K :=
  liftNCRingHom (RingHom.id K) (coordinateCharacter x) (fun _ _ => mul_comm _ _)

theorem torusEvaluation_single (x : α → Kˣ) (u : α → ℤ) (c : K) :
    torusEvaluation x (single u c) = c * ∏ i, (x i : K) ^ u i := by
  unfold torusEvaluation
  erw [liftNCRingHom_single]
  exact congrArg (fun z => c * z) (pointOnWeights_value x u)

theorem torusEvaluation_basis (x : α → Kˣ) (j : α) :
    torusEvaluation x (single (Pi.basisFun ℤ α j) 1) = (x j : K) := by
  classical
  have hj : Pi.basisFun ℤ α j = fun i => if i = j then 1 else 0 := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [hj, torusEvaluation_single, one_mul]
  change torusCharacter x _ = _
  rw [← pointOnWeights_value, pointOnWeights_coordinate]
  rfl

variable [CharZero K]

noncomputable def orbitTuple (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) :
    Option α → Kˣ := fun i => i.elim
  (if h : 0 < m then Units.mk0 (m : K) (Nat.cast_ne_zero.mpr h.ne') else 1)
  (fun j => Units.mk0 (g j ^ m) (pow_ne_zero _ (hg j)))

noncomputable def torusOrbit (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) :
    (Sp (AddMonoidAlgebra K (Option α → ℤ))).pt K :=
  Sp.pt (torusEvaluation (orbitTuple g hg m))

theorem stratum_orbit_values {W : Scheme.{0}}
    (i : W ⟶ Sp (AddMonoidAlgebra K (Option α → ℤ)))
    (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) (hm : 0 < m) (z : W.pt K)
    (hz : i.pt z = torusOrbit g hg m) :
    (i ≫ Sp.map singleZeroRingHom).pt z = Sp.pt (RingHom.id K) ∧
      z.eval (stratumUnits i none).val = m ∧
      ∀ j, z.eval (stratumUnits i (some j)).val = g j ^ m := by
  rw [Scheme.pt.pt_comp, hz, torusOrbit, Sp.map_pt, Sp.toRingHom_pt]
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg Sp.pt
    apply RingHom.ext
    intro c
    change torusEvaluation _ (single 0 c) = c
    simp [torusEvaluation_single]
  · rw [stratumUnits_eval, hz, torusOrbit, Sp.toRingHom_pt, torusEvaluation_basis]
    simp [orbitTuple, hm]
  · intro j
    rw [stratumUnits_eval, hz, torusOrbit, Sp.toRingHom_pt, torusEvaluation_basis]
    rfl

end Q474.Geometry
