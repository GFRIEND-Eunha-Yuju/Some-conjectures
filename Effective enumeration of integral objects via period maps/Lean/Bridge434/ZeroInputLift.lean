import ZeroJoinChart

open AlgebraicGeometry Bridge434.Cech MvPolynomial
namespace ZeroJoin

variable {U : Type*} [CommRing U] {k : ℕ}

theorem input_surjective (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤) :
    Function.Surjective (eval₂Hom (algebraMap ℤ U) l) := by
  have hr : Subring.closure (Set.range l) ≤ (eval₂Hom (algebraMap ℤ U) l).range := by
    apply Subring.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨X j, by simp⟩
  rw [hl] at hr
  intro u
  exact hr (show u ∈ (⊤ : Subring U) from trivial)

theorem input_map_surjective (σ : Type*) (l : Fin k → U)
    (hl : Subring.closure (Set.range l) = ⊤) :
    Function.Surjective (MvPolynomial.map (σ := σ) (eval₂Hom (algebraMap ℤ U) l)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C u =>
    obtain ⟨v, rfl⟩ := input_surjective l hl u
    exact ⟨C v, by rw [map_C]⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, by rw [map_add]⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * X i, by rw [map_mul, map_X]⟩

private theorem lift_array {σ ι : Type*} (l : Fin k → U)
    (hl : Subring.closure (Set.range l) = ⊤) (p : ι → MvPolynomial σ U) :
    ∃ pp : ι → MvPolynomial σ (MvPolynomial (Fin k) ℤ),
      (fun j => MvPolynomial.map (eval₂Hom (algebraMap ℤ U) l) (pp j)) = p := by
  obtain ⟨pp, hp⟩ := Classical.axiomOfChoice fun j => input_map_surjective σ l hl (p j)
  exact ⟨pp, funext hp⟩

theorem Chart.input_lifts {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : Chart D U A B d w k)
    (p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U)
    (q : Fin k → MvPolynomial (Fin d) U) :
    ∃ (rr : Fin w → MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ))
      (pp : Fin d → MvPolynomial (Fin d ⊕ Fin d) (MvPolynomial (Fin k) ℤ))
      (qq : Fin k → MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ)),
      (fun j => MvPolynomial.map (eval₂Hom (algebraMap ℤ U) T.l) (rr j)) = T.P.relation ∧
      (fun j => MvPolynomial.map (eval₂Hom (algebraMap ℤ U) T.l) (pp j)) = p ∧
      (fun j => MvPolynomial.map (eval₂Hom (algebraMap ℤ U) T.l) (qq j)) = q := by
  obtain ⟨rr, hr⟩ := lift_array T.l T.generate T.P.relation
  obtain ⟨pp, hp⟩ := lift_array T.l T.generate p
  obtain ⟨qq, hq⟩ := lift_array T.l T.generate q
  exact ⟨rr, pp, qq, hr, hp, hq⟩

end ZeroJoin
