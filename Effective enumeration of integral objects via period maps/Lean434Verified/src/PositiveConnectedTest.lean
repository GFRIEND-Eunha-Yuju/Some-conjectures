import PositiveConnectedCover
import PositiveConnectedEff

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace Positive
variable {X : Type*} [TopologicalSpace X] {m k : ℕ}

theorem coverCrosses_iff_formula (U : Fin m → Set X)
    (P : Fin m → Projected.Code qbar (Fin k))
    (he : ∀ i j, (U i ∩ U j).Nonempty ↔
      ∃ x, Projected.formula ℂ (P i) x ∧ Projected.formula ℂ (P j) x) :
    coverCrosses U ↔ connectedFormula P := by
  have hn (i : Fin m) : (∃ x, x ∈ U i) ↔ ∃ x, Projected.formula ℂ (P i) x := by
    simpa only [Set.Nonempty, Set.mem_inter_iff, and_self] using he i i
  have hm (i j : Fin m) : (∃ x, x ∈ U i ∧ x ∈ U j) ↔
      ∃ x, Projected.formula ℂ (P i) x ∧ Projected.formula ℂ (P j) x := he i j
  simp only [coverCrosses, connectedFormula, exists_and_left, hn, hm]

theorem preconnectedSpace_iff_formula (U : Fin m → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) (hp : ∀ i, IsPreconnected (U i))
    (P : Fin m → Projected.Code qbar (Fin k))
    (he : ∀ i j, (U i ∩ U j).Nonempty ↔
      ∃ x, Projected.formula ℂ (P i) x ∧ Projected.formula ℂ (P j) x) :
    PreconnectedSpace X ↔ connectedFormula P :=
  (preconnectedSpace_cover_iff U ho hc hp).trans (coverCrosses_iff_formula U P he)

theorem connectedSpace_iff_formula (U : Fin m → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) (hp : ∀ i, IsPreconnected (U i))
    (P : Fin m → Projected.Code qbar (Fin k))
    (he : ∀ i j, (U i ∩ U j).Nonempty ↔
      ∃ x, Projected.formula ℂ (P i) x ∧ Projected.formula ℂ (P j) x) :
    ConnectedSpace X ↔ (∃ i x, Projected.formula ℂ (P i) x) ∧ connectedFormula P := by
  constructor
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i,hi⟩ := hc x
    obtain ⟨z,hz,_⟩ := (he i i).mp ⟨x,hi,hi⟩
    exact ⟨⟨i,z,hz⟩,(preconnectedSpace_iff_formula U ho hc hp P he).mp inferInstance⟩
  · rintro ⟨⟨i,x,hx⟩,h⟩
    obtain ⟨z,_⟩ := (he i i).mpr ⟨x,hx,hx⟩
    letI : PreconnectedSpace X := (preconnectedSpace_iff_formula U ho hc hp P he).mpr h
    exact { toPreconnectedSpace := inferInstance, toNonempty := ⟨z⟩ }

theorem can_connected_nonempty :
    Can (INPUT m k : ℕ, INPUT P : Fin m → Projected.Code qbar (Fin k),
      getE ((∃ i x, Projected.formula ℂ (P i) x) ∧ connectedFormula P)) := by
  eff_intro m k P
  eff

#print axioms connectedSpace_iff_formula
#print axioms can_connected_nonempty
end Positive
