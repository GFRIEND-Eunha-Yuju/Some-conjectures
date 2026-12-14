import Q476.GrowthTableSolver
import Q476.AlgoInput

/-! Interpretation of a computed answer in a field presented by a power basis. -/
namespace Q476.Growth

open Algo Polynomial

variable {n d : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))
  {K : Type} [Field K] [NumberField K]
  (θ : K) (b : Module.Basis (Fin (n+1)) ℚ K)
  (hpow : ∀ i, b i = θ ^ i.val) (hrel : θ ^ (n+1) = ∑ i, p i • b i)

include hpow hrel in
theorem powerTable_mul (x y : Fin (n+1) → ℚ) :
    b.equivFun.symm ((tableOfPowers p).mul x y) =
      b.equivFun.symm x * b.equivFun.symm y := by
  rw [tableOfPowers_eq_tableOfBasis p θ b hpow hrel]
  exact tableOfBasis_mul b x y

noncomputable def powerInterpretation : PowerField p hirr ≃+* K :=
  StructureTable.realization (valid_power_table p hirr) b.equivFun.symm
    (powerTable_mul p θ b hpow hrel)

theorem powerInterpretation_apply (x : PowerField p hirr) :
    powerInterpretation p hirr θ b hpow hrel x = ∑ i, x.val i • θ ^ i.val := by
  change b.equivFun.symm x.val = _
  rw [b.equivFun_symm_apply]
  simp only [hpow]

variable [DecidableEq K]

/-- The subtype returned by the selected-certificate solver can be read
    directly in the user's power basis. No change to its progression list
    or to the input time is necessary. -/
theorem powerAnswer (a : Algo.Instance (PowerField p hirr) d)
    (f : NormalPoint (PowerField p hirr) d → Option (NormalPoint (PowerField p hirr) d))
    (defined : OrbitDefined f a.P) (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (answer : {out : List (ℕ × ℕ) // ∀ m, Covers out m ↔
      ∃ Q, partialIterate f m a.P = some Q ∧
        ∀ q ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val q = 0}) (m : ℕ) :
    Covers answer.val m ↔
    ∃ Q, partialIterate
        (projectiveStep (a.charts.map (mapChart (powerInterpretation p hirr θ b hpow hrel).toRingHom))) m
        (mapNormal (powerInterpretation p hirr θ b hpow hrel).toRingHom a.P) = some Q ∧
      hit (fun x : NormalPoint K d => x.val)
        (a.target.map (PolyExpr.mapCoeffs (powerInterpretation p hirr θ b hpow hrel).toRingHom)) Q = true := by
  refine (answer.property m).trans (Iff.trans ?_ (StructureTable.hits_realization
    (valid_power_table p hirr) b.equivFun.symm (powerTable_mul p θ b hpow hrel) a m))
  rw [← atlasOrbit_iterate Subtype.val decode a.charts f a.P defined atlas m]
  exact exists_congr fun Q => and_congr_right fun _ =>
    (hit_iff_of_map Subtype.val a.target (a.target.map PolyExpr.toMv) rfl Q).symm

end Q476.Growth
