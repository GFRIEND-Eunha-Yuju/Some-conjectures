import IntEverywhere

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia MvPolynomial

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

noncomputable def intVariables (n : ℕ) : List (MvPolynomial (Fin n) ℤ) := List.ofFn X

theorem intVariables_adjoin (n : ℕ) :
    Algebra.adjoin ℤ {z | z ∈ intVariables n} = ⊤ := by
  apply top_unique
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin ℤ {z | z ∈ intVariables n}).algebraMap_mem a
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin
      (show X i ∈ intVariables n from List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem intVariables_map {L : Type} [Field L] (x : List L) :
    (intVariables x.length).map (aeval x.get) = x := by
  simp only [intVariables, List.map_ofFn, Function.comp_def, aeval_X]
  exact List.ofFn_get x

theorem intVariables_iff {L : Type} [Field L] [NumberField L] (x : List L)
    (q : Ideal (𝓞 L)) [q.IsPrime] :
    (∀ z ∈ x, integralAt q z) ↔
      ∃! ψ : MvPolynomial (Fin x.length) ℤ →+* (localAlgebra (F := L) ℤ q),
        ∀ z, (ψ z : L) = aeval x.get z := by
  rw [← extend_localized_base q (aeval x.get)
    (fun r => (localAlgebra (F := L) ℤ q).algebraMap_mem r) (intVariables_adjoin x.length)]
  have h := intVariables_map x
  exact (show (∀ z ∈ x, integralAt q z) ↔
    ∀ z ∈ (intVariables x.length).map (aeval x.get), integralAt q z by rw [h]).trans
      List.forall_mem_map

theorem can_int_coordinates :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL (L : Fin (m + 1) → IntermediateField K E), INPUT b : Fin (m + 1) → List E,
      ALL (_ : ∀ j, IntermediateField.adjoin K {z | z ∈ b j} = L j)
        (x : ∀ j, List (L j)),
      getE (fun j => (x j).map (algebraMap (L j) E)) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∀ z ∈ x j, integralAt q z)) := by
  eff_intro K E _ _ _ _ hK hE hi s m L b hb x hx
  have he (j : Fin (m + 1)) :
      (intVariables (x j).length).map (fun z => algebraMap (L j) E (aeval (x j).get z)) =
      (x j).map (algebraMap (L j) E) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (algebraMap (L j) E)) (intVariables_map (x j))
  simp_rw [intVariables_iff]
  eff_apply can_int_everywhere K E hi s m L b hb
    (fun j => MvPolynomial (Fin (x j).length) ℤ) ℤ
    (fun _ _ j q hq _ r => (localAlgebra (F := L j) ℤ q).algebraMap_mem r)
    (fun j => aeval (x j).get) (fun j => intVariables (x j).length)
    (fun j => intVariables_adjoin (x j).length)
  all_goals first | eff | (simp_rw [he]; eff)

#print axioms can_int_coordinates
end Q478.External


