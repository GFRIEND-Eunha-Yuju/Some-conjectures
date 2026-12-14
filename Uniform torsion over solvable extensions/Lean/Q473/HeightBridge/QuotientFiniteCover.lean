import Q473.HeightBridge.QuotientCover

/-! # Finite homogeneous refinements retaining local data -/

open AlgebraicGeometry MvPolynomial

namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {D k : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] [Finite D]

/-- A finite coordinate cover by affine opens makes the quotient Proj compact. -/
theorem quotient_compactSpace : CompactSpace (Proj (quotientPieces I)) := by
  have hu : (Set.univ : Set (Proj (quotientPieces I))) =
      ⋃ i, (coordinateOpen I i : Set (Proj (quotientPieces I))) := by
    apply Set.Subset.antisymm
    · intro p _
      exact Set.mem_iUnion.mpr (exists_coordinateOpen I p)
    · exact Set.subset_univ _
  refine ⟨?_⟩
  rw [hu]
  apply isCompact_iUnion
  intro i
  exact (Proj.isAffineOpen_basicOpen (quotientPieces I) _
    (quotientPieces_mem I (isHomogeneous_X k i)) one_pos).isCompact

/-- Every chart is nonempty and lies in a single coordinate open. The
chosen datum is constant on the chart and satisfies the given pointwise
predicate at every point of that chart. -/
theorem quotient_finite_cover [Nonempty (Proj (quotientPieces I))] {T : Type}
    (B : Proj (quotientPieces I) → T → Prop)
    (localData : ∀ p : Proj (quotientPieces I), ∃ U : (Proj (quotientPieces I)).Opens,
      p ∈ U ∧ ∃ f : T, ∀ x ∈ U, B x f) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Q : A → MvPolynomial D k) (d : A → ℕ) (j : A → D) (f : A → T),
      let opens := fun a => Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))
      (∀ a, (Q a).IsHomogeneous (d a)) ∧ (∀ a, 0 < d a) ∧
      (∀ a, (opens a : Set (Proj (quotientPieces I))).Nonempty) ∧
      (∀ x, ∃ a, x ∈ opens a) ∧ (∀ a, opens a ≤ coordinateOpen I (j a)) ∧
      (∀ a, ∀ x ∈ opens a, B x (f a)) := by
  classical
  let _ := quotient_compactSpace I
  have pointed (p : Proj (quotientPieces I)) :
      ∃ (Q : MvPolynomial D k) (d : ℕ) (j : D) (f : T),
        Q.IsHomogeneous d ∧ 0 < d ∧
        p ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q) ∧
        Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q) ≤ coordinateOpen I j ∧
        ∀ x ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q), B x f := by
    obtain ⟨U, hp, f, hf⟩ := localData p
    obtain ⟨j, hj⟩ := exists_coordinateOpen I p
    obtain ⟨Q, d, hd, hpos, hmem, hle⟩ :=
      exists_quotient_basicOpen I (U ⊓ coordinateOpen I j) p ⟨hp, hj⟩
    exact ⟨Q, d, j, f, hd, hpos, hmem, hle.trans inf_le_right,
      fun x hx => hf x (hle hx).1⟩
  choose Q d j f hd hpos hmem hcoord hB using pointed
  let V := fun p => Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q p))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (V p : Set (Proj (quotientPieces I)))) (fun p => (V p).isOpen)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hmem p⟩)
  have cover (x : Proj (quotientPieces I)) : ∃ p : ↥s, x ∈ V p.val := by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hps, hx⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p, hps⟩, hx⟩
  obtain ⟨p, _⟩ := cover (Classical.arbitrary (Proj (quotientPieces I)))
  exact ⟨↥s, inferInstance, ⟨p⟩, fun a => Q a.val, fun a => d a.val, fun a => j a.val,
    fun a => f a.val, fun a => hd a.val, fun a => hpos a.val,
    fun a => ⟨a.val, hmem a.val⟩, cover, fun a => hcoord a.val, fun a => hB a.val⟩

end Q473.Height
