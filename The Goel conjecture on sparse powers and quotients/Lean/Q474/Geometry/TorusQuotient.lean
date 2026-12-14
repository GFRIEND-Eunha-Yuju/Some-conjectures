import Q474.Geometry.ProjectedEquations

/-! Pointwise quotient of a Laurent zero locus by its redundant coordinates. -/

namespace Q474.Geometry

variable {K α κ ι : Type*} [Field K] [Fintype α] [Fintype κ]

theorem pointOnWeights_surjective :
    Function.Surjective (pointOnWeights (K := K) (κ := α)) := by
  classical
  intro χ
  refine ⟨fun i => (χ (Pi.basisFun ℤ α i)).toMul, ?_⟩
  apply (Pi.basisFun ℤ α).ext
  intro i
  have hcoord : Pi.basisFun ℤ α i = fun j => if j = i then 1 else 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  exact (congrArg (pointOnWeights (fun j => (χ (Pi.basisFun ℤ α j)).toMul)) hcoord).trans
    (pointOnWeights_coordinate _ i)

theorem projectTorusPoint_surjective (S : ι → Finset (α → ℤ))
    (e : characterSaturation (supportDifferenceLattice S) ≃ₗ[ℤ] (κ → ℤ)) :
    Function.Surjective (projectTorusPoint (K := K) e) := by
  classical
  intro y
  obtain ⟨χ, hχ⟩ := supportRestriction_surjective S ((pointOnWeights y).comp e.toLinearMap)
  obtain ⟨x, rfl⟩ := pointOnWeights_surjective χ
  refine ⟨x, ?_⟩
  have h (u : κ → ℤ) : pointOnWeights (projectTorusPoint e x) u = pointOnWeights y u := by
    rw [projectTorusPoint_weights]
    have hu := DFunLike.congr_fun hχ (e.symm u)
    change pointOnWeights x (e.symm u).val = pointOnWeights y (e (e.symm u)) at hu
    rwa [e.apply_symm_apply] at hu
  funext i
  have hi := h (fun j => if j = i then 1 else 0)
  rw [pointOnWeights_coordinate, pointOnWeights_coordinate] at hi
  exact congrArg Additive.toMul hi

/-- The family here consists of all minimally supported equations.
Every member of the original space is in the span of this family. -/
def allMinimalEquations (I : Submodule K ((α → ℤ) →₀ K)) :
    {p // MinimalSupport (torusVanishingSpace I) p} → ((α → ℤ) →₀ K) :=
  Subtype.val

noncomputable def torusQuotientLattice (I : Submodule K ((α → ℤ) →₀ K)) :
    Submodule ℤ (α → ℤ) :=
  characterSaturation (supportDifferenceLattice (fun i => (allMinimalEquations I i).support))

theorem torusQuotient_preimage (I : Submodule K ((α → ℤ) →₀ K))
    (e : torusQuotientLattice I ≃ₗ[ℤ] (κ → ℤ)) (x : α → Kˣ) :
    projectTorusPoint e x ∈ torusZeros (projectedEquations e I) ↔ x ∈ torusZeros I := by
  classical
  constructor
  · intro hx
    have hmin : torusVanishingSpace I ≤
        LinearMap.ker (Finsupp.linearCombination K (torusCharacter x)) := by
      rw [← span_minimalSupport (torusVanishingSpace I)]
      apply Submodule.span_le.mpr
      intro p hp
      change MinimalSupport (torusVanishingSpace I) p at hp
      have hs : p.support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => hp.2.1 (Finsupp.support_eq_empty.mp h)
      obtain ⟨a, ha⟩ := hs
      have hr : ↑p.support ⊆ Set.range (restoreWeight _ e a) := by
        intro u hu
        have hdiff : u - a ∈ torusQuotientLattice I :=
          le_characterSaturation _ (supportDifference_mem
            (fun i => (allMinimalEquations I i).support) (i := ⟨p, hp⟩) hu ha)
        refine ⟨e ⟨u - a, hdiff⟩, ?_⟩
        change (e.symm (e ⟨u - a, hdiff⟩)).val + a = u
        rw [e.symm_apply_apply]
        exact sub_add_cancel _ _
      obtain ⟨q, hq⟩ := (Finsupp.mem_range_embDomain_iff _ _).2 hr
      have hvan := (restored_vanishing_iff e I a q).mp (by rw [hq]; exact hp.1)
      rw [projectedEquations_vanishing] at hvan
      change Finsupp.linearCombination K (torusCharacter x) p = 0
      rw [← hq, restoreWeight_evaluation, hx q hvan, mul_zero]
    intro p hp
    exact LinearMap.mem_ker.mp (hmin (show p ∈ torusVanishingSpace I from
      fun _ hy => hy p hp))
  · intro hx q hq
    exact hq x hx

/-- The quotient is surjective on K-points, the original zero set is its
full inverse image and the projected stabilizer is finite. -/
theorem torusQuotient_spec (I : Submodule K ((α → ℤ) →₀ K))
    (e : torusQuotientLattice I ≃ₗ[ℤ] (κ → ℤ)) :
    Function.Surjective (projectTorusPoint (K := K) e) ∧
    (projectTorusPoint e ⁻¹' torusZeros (projectedEquations e I) = torusZeros I) ∧
    (torusStabilizer (projectedEquations e I)).Finite := by
  refine ⟨projectTorusPoint_surjective (fun i => (allMinimalEquations I i).support) e,
    Set.ext (torusQuotient_preimage I e), ?_⟩
  exact projected_stabilizer_finite I (allMinimalEquations I) (fun i => i.property) e

/-- A choice of quotient coordinates is always available in the rank of the
primitive lattice. This existence statement uses no given coordinate map. -/
theorem exists_torusQuotient (I : Submodule K ((α → ℤ) →₀ K)) :
    ∃ e : torusQuotientLattice I ≃ₗ[ℤ] (Fin (Module.finrank ℤ (torusQuotientLattice I)) → ℤ),
      Function.Surjective (projectTorusPoint (K := K) e) ∧
      (projectTorusPoint e ⁻¹' torusZeros (projectedEquations e I) = torusZeros I) ∧
      (torusStabilizer (projectedEquations e I)).Finite := by
  let e := (Module.finBasis ℤ (torusQuotientLattice I)).equivFun
  exact ⟨e, torusQuotient_spec I e⟩

/-- A nonempty proper zero set cannot give the rank-zero quotient. -/
theorem torusQuotient_rank_pos (I : Submodule K ((α → ℤ) →₀ K))
    {x y : α → Kˣ} (hx : x ∈ torusZeros I) (hy : y ∉ torusZeros I) :
    0 < Module.finrank ℤ (torusQuotientLattice I) := by
  obtain ⟨e, _, _, _⟩ := exists_torusQuotient I
  apply Nat.pos_of_ne_zero
  intro hzero
  have hxy : projectTorusPoint e x = projectTorusPoint e y := by
    funext i
    exact False.elim (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hzero))
  have hp := (torusQuotient_preimage I e x).2 hx
  rw [hxy] at hp
  exact hy ((torusQuotient_preimage I e y).1 hp)

end Q474.Geometry
