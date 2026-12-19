import PositiveMatrixBounds
import FieldCodeBase
import FieldCodeBound
import FrameDiscr

open NumberField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open MvPolynomial
namespace Q478.External
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

theorem positive_coeff_field (K : IntermediateField ℚ ℂ) {a : ℕ} (coeff : Fin a → qbar)
    (c : MvPolynomial (Fin a) ℤ) :
    (eval₂Hom (Int.castRingHom qbar) coeff c : ℂ) ∈ fieldCodeBase K (List.ofFn coeff) := by
  let O := (fieldCodeBase K (List.ofFn coeff)).toSubfield.toSubring
  let j := qbar.val.toRingHom
  let g : ℤ →+* O := (j.comp (Int.castRingHom qbar)).codRestrict O (by
    intro z
    change j (z : qbar) ∈ O
    rw [map_intCast]
    exact intCast_mem O z)
  have h : ∀ i, j (coeff i) ∈ O := fun i =>
    fieldCodeBase_mem K _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  change j (eval₂Hom (Int.castRingHom qbar) coeff c) ∈ O
  have he : j (eval₂Hom (Int.castRingHom qbar) coeff c) =
      c.eval₂ (j.comp (Int.castRingHom qbar)) (fun i => j (coeff i)) :=
    MvPolynomial.map_eval₂Hom (Int.castRingHom qbar) coeff j c
  rw [he]
  exact polynomial_subring O g (fun i => j (coeff i)) h c

theorem can_positive_joint_bound :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), ALL (_ : ∃ x ∈ s, x ≠ 0),
      INPUT a : ℕ, INPUT coeff : Fin a → qbar,
      SOME (d : ℕ), ensureE (K ≤ fieldCodeBase K (List.ofFn coeff) ∧
        (∀ c : MvPolynomial (Fin a) ℤ, (eval₂Hom (Int.castRingHom qbar) coeff c : ℂ) ∈
          fieldCodeBase K (List.ofFn coeff)) ∧
        (NumberField.discr (fieldCodeBase K (List.ofFn coeff))).natAbs ≤ d ∧
        (∀ (p : Nat.Primes), d < p.val → ∀ ι : qbar →+* Qpbar p,
          ¬ ∀ x ∈ s, x ∈ (finPlace K ι).asIdeal) ∧
        (∀ (p : Nat.Primes), d < p.val → ∀ ι : qbar →+* Qpbar p,
          ∀ c : MvPolynomial (Fin a) ℤ, ‖ι (eval₂Hom (Int.castRingHom qbar) coeff c)‖ ≤ 1))
        (getE d ∧ₑ nfData (fieldCodeBase K (List.ofFn coeff)))) := by
  letI := enum_algebraic
  eff_intro K _ hK s hs a coeff
  eff_have hE : nfData (fieldCodeBase K (List.ofFn coeff))
  · eff
  eff_obtain α c hc (ha) := can_field_primitive (fieldCodeBase K (List.ofFn coeff))
  · eff
  eff_have hB : getE (badPrimeJointBound ([(c,[])],0))
  · eff_apply can_field_bound c [] <;> eff
  eff_obtain u hu := can_positive_local_bound K s hs
  · eff
  eff_obtain v hv := can_positive_matrix_bounds a coeff
  · eff
  · eff
  eff_use (badPrimeJointBound ([(c,[])],0) + u + v)
  eff_split
  · eff_split <;> eff
  refine ⟨fieldCodeBase_incl K _, positive_coeff_field K coeff, ?_, ?_, ?_⟩
  · apply (coded_discr α c hc).trans
    simp only [badPrimeJointBound, badPrimeListBound, List.foldr_cons, List.foldr_nil, badBound]
    omega
  · exact fun p hp => hu.2 p (by omega)
  · exact fun p hp => hv.2 p (by omega)

#print axioms positive_coeff_field
#print axioms can_positive_joint_bound
end Q478.External
