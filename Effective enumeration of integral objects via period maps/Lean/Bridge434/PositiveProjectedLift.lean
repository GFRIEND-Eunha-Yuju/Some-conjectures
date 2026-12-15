import PositiveProjected

open MvPolynomial
namespace Positive
open scoped Classical
set_option maxHeartbeats 900000
variable {F I J D U V W : Type} [Field F]

private theorem lift_list {R : Type} [CommRing R] (f : R →+* F)
    (l : List (MvPolynomial D F))
    (h : ∀ p ∈ l, (p.coeffs : Set F) ⊆ Set.range f) :
    ∃ l' : List (MvPolynomial D R), l'.map (MvPolynomial.map f) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p l ih =>
    obtain ⟨q,hq⟩ := mem_range_map_iff_coeffs_subset.mpr (h p (by simp))
    obtain ⟨r,hr⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨q :: r, by rw [List.map_cons, hq, hr]⟩

private noncomputable def projected_coeffs (P : Projected F I) : Finset F :=
  P.equations.toFinset.biUnion fun p => p.coeffs

private theorem lift_one {R : Type} [CommRing R] (f : R →+* F)
    (P : Projected F I) (h : ∀ t ∈ projected_coeffs P, t ∈ Set.range f) :
    ∃ P' : Projected R I, ∀ x, P'.Holds f x ↔ P.Holds (RingHom.id F) x := by
  obtain ⟨l,hl⟩ := lift_list f P.equations (fun p hp t ht =>
    h t (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, ht⟩))
  refine ⟨⟨P.count,l⟩, ?_⟩
  intro x
  unfold Projected.Holds
  dsimp only
  rw [← hl]
  simp only [List.forall_mem_map, eval₂_map, RingHom.id_comp]

theorem projected_lift [Finite U] [Finite V] [Finite W]
    (P : U → Projected F I) (Q : V → Projected F J)
    (C : W → MvPolynomial D F) (extra : List F) :
    ∃ (a : ℕ) (coeff : Fin a → F)
      (P' : U → Projected (MvPolynomial (Fin a) ℤ) I)
      (Q' : V → Projected (MvPolynomial (Fin a) ℤ) J)
      (C' : W → MvPolynomial D (MvPolynomial (Fin a) ℤ)),
      (∀ t ∈ extra, t ∈ Set.range coeff) ∧
      (∀ i x, (P' i).Holds (eval₂Hom (Int.castRingHom F) coeff) x ↔
        (P i).Holds (RingHom.id F) x) ∧
      (∀ j x, (Q' j).Holds (eval₂Hom (Int.castRingHom F) coeff) x ↔
        (Q j).Holds (RingHom.id F) x) ∧
      ∀ w, MvPolynomial.map (eval₂Hom (Int.castRingHom F) coeff) (C' w) = C w := by
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  let s := extra.toFinset ∪ ((Finset.univ.biUnion fun i => projected_coeffs (P i)) ∪
    ((Finset.univ.biUnion fun j => projected_coeffs (Q j)) ∪
     (Finset.univ.biUnion fun w => (C w).coeffs)))
  let e := Fintype.equivFin ↥s
  let coeff : Fin (Fintype.card ↥s) → F := fun i => (e.symm i).val
  let f := eval₂Hom (Int.castRingHom F) coeff
  have hc (t : F) (ht : t ∈ s) : t ∈ Set.range coeff := by
    exact ⟨e ⟨t,ht⟩, by simp [coeff]⟩
  have hf (t : F) (ht : t ∈ s) : t ∈ Set.range f := by
    obtain ⟨i,rfl⟩ := hc t ht
    exact ⟨X i, by simp [f]⟩
  choose P' hp using fun i => lift_one f (P i) (fun t ht =>
    hf t (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩))))
  choose Q' hq using fun j => lift_one f (Q j) (fun t ht =>
    hf t (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩)))))
  have hm (w : W) : ∃ p, MvPolynomial.map f p = C w := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro t ht
    exact hf t (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ht⟩))))
  choose C' hC using hm
  exact ⟨_, coeff, P', Q', C', fun t ht =>
    hc t (Finset.mem_union_left _ (List.mem_toFinset.mpr ht)), hp, hq, hC⟩

#print axioms projected_lift
end Positive
