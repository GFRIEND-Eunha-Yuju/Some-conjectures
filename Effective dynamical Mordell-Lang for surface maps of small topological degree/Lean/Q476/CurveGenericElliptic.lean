import Q476.CurveGenericPeriodic
import Q476.CurveGenericReturn
import Q476.CurveEllipticGraphBase
import Q476.CurveTailElliptic

/-! A translation identity at the generic point specializes to a graph
on a cofinite subset. The graph determines the projection there. -/

namespace Q476.CurveGenericValues

open Q476.Algo Q476.CurveTail Q476.CurveEllipticGraph Filter AlgebraicCurve
open AlgebraicCurve.SemilinearAut Q476.CurveGenusOneAction

variable {L F : Type*} [Field L] [Field F] [Algebra L F] [DecidableEq L]

private theorem generic_translation [IsAlgClosed L] [CharZero L]
    [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (σ : F ≃ₐ[L] F) (genus : genusFF L F = 1)
    (moved : ∀ v : Place L F, ofAlgAut σ • v ≠ v) :
    ∃ W : WeierstrassCurve L, W.IsElliptic ∧
      ∃ (T : W.toAffine.Point) (u : Fin 3 → F), Transcendental L (u 1) ∧
        DNF.Holds (DNF.baseChange (algebraMap L F) (graph T))
          (Sum.elim u (fun i => σ (u i))) := by
  classical
  have places : Nonempty (Place L F) := by
    by_contra empty
    obtain ⟨t, ht, _, _⟩ := IsCurveOver.exists_separating_transcendental (K := L) (F := F)
    obtain ⟨a, ha⟩ := CurveDifferenceConstant.regular_constant (K := L) (x := t)
      (fun v => (empty ⟨v⟩).elim)
    rw [← ha] at ht
    exact ht (isAlgebraic_algebraMap _)
  obtain ⟨D, _⟩ := CurvePointEval.exists_model genus places.some
  let _ := D.elliptic
  have free (v : Place L F) : (ofAlgAut σ)⁻¹ • v ≠ v := by
    intro same
    exact moved v (by rw [← same, smul_inv_smul, same])
  have hne := (x_ne_of_moved_place D.O σ (moved D.O) D.hx D.ox).symm
  have tr : Transcendental L D.x := by
    intro alg
    have hm : D.x ∈ algebraicClosure L F := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L F)] at hm
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hm
    apply hne
    rw [← ha, σ.commutes]
  let _ : (D.W.baseChange F).toAffine.IsElliptic := by
    change (D.W.map (algebraMap L F)).IsElliptic
    infer_instance
  have hp := (D.W.baseChange F).toAffine.equation_iff_nonsingular.mp D.eq
  have hq := (D.W.baseChange F).toAffine.equation_iff_nonsingular.mp (equation_image σ D.eq)
  obtain ⟨T, add⟩ := CurveDifferenceConstant.exists_translation_of_xDiff D.W hp hq hne
    (CurveGenusOneClass.regular D σ genus free hne)
  refine ⟨D.W, D.elliptic, T, ![1, D.x, D.y], tr, ?_⟩
  have image : (fun i : Fin 3 => σ (![1, D.x, D.y] i)) = ![1, σ D.x, σ D.y] := by
    funext i
    fin_cases i
    · exact map_one σ
    · rfl
    · rfl
  rw [image]
  exact (holds_baseChange_graph (F := F) D.W T (.some _ _ hp) (.some _ _ hq)).mpr add

variable {d : ℕ} {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

private theorem translation_projection (g : ReturnGeometry C H charts j r surface)
    (W : WeierstrassCurve L) [W.IsElliptic] (T : W.toAffine.Point)
    (v : Points C → Fin 3 → L)
    (holds : ∀ᶠ P in cofinite, DNF.Holds (graph T) (Sum.elim (v P) (v (returned g P)))) :
    ∃ t : Points C → W.toAffine.Point, (∀ᶠ P in cofinite, v P = point (t P)) ∧
      ∀ᶠ P in cofinite, Good charts j C t (fun z => z + T) P := by
  classical
  have selectPoint (P : Points C) : ∃ z : W.toAffine.Point,
      DNF.Holds (graph T) (Sum.elim (v P) (v (returned g P))) →
        v P = point z ∧ v (returned g P) = point (z + T) := by
    by_cases h : DNF.Holds (graph T) (Sum.elim (v P) (v (returned g P)))
    · obtain ⟨z, hz⟩ := (graph_exact T _ _).mp h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun bad => (h bad).elim⟩
  choose t selected using selectPoint
  refine ⟨t, holds.mono (fun P h => (selected P h).1), ?_⟩
  have tends : Tendsto (returned g) cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton (returned_fibers g)
  filter_upwards [holds, tends.eventually holds] with P h hnext
  intro Q run
  rw [← returned_eq g P Q run]
  exact point_injective ((selected (returned g P) hnext).1.symm.trans (selected P h).2)

variable [CharZero L] [Encodable L] [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]

theorem elliptic [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
    (accurate : CurveEllipticEscape.Accurate code error)
    (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F ≃ₐ[L] F) (compat : Compatible E σ charts j)
    (genus : genusFF L F = 1) (a : Fin d → F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) :
    (CurveTailElliptic.verifier code error accurate).Complete charts j r C H := by
  classical
  by_cases fixed : ∃ v : Place L F, ofAlgAut σ • v = v
  · obtain ⟨v, hv⟩ := fixed
    exact complete_periodic _ g E σ compat a coords (stabilizer_twelfth genus v σ hv)
  obtain ⟨W, ell, T, u, tr, generic⟩ :=
    generic_translation σ genus (fun v h => fixed ⟨v, h⟩)
  let _ : W.IsElliptic := ell
  let v (P : Points C) (i : Fin 3) := E.value (u i) P
  have holds : ∀ᶠ P in cofinite, DNF.Holds (graph T) (Sum.elim (v P) (v (returned g P))) := by
    have agree (i : Fin 3 ⊕ Fin 3) : ∀ᶠ P in cofinite,
        Sum.elim (v P) (v (returned g P)) i =
          E.value (Sum.elim u (fun k => σ (u k)) i) P := by
      cases i with
      | inl i => exact Eventually.of_forall (fun _ => rfl)
      | inr i =>
        filter_upwards [compat (u i), eventually_legal g] with P move legal
        exact move _ legal
    filter_upwards [E.eventually_iff (graph T) (Sum.elim u (fun i => σ (u i)))
      (fun P => Sum.elim (v P) (v (returned g P))) agree] with P transfer
    exact transfer.mp generic
  obtain ⟨t, ht, law⟩ := translation_projection g W T v holds
  refine CurveTailElliptic.complete code error accurate charts j r C H surface g W T t ?_ ?_ law
  · intro z
    have bad : Set.Finite {P | ¬ v P = point (t P)} := ht
    apply (bad.union (E.fibers (u 1) tr (point z 1))).subset
    intro P hz
    by_cases h : v P = point (t P)
    · change t P = z at hz
      rw [hz] at h
      exact Or.inr (congrFun h 1)
    · exact Or.inl h
  · intro i
    obtain ⟨p, q, eq⟩ := E.rational (fun P => P.val) a gen coords (u i)
    refine ⟨p, q, ?_⟩
    filter_upwards [ht, eq] with P h fraction
    exact ⟨fraction.1, (congrFun h i).symm.trans fraction.2⟩

end Q476.CurveGenericValues
