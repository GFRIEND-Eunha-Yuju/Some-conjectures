import DengTensorLine

/-! # Evaluation of an ordinary tensor power on independent covectors

Reverse the construction of `tensor_line_of_dual` at the generic point.
The multilinear map is regular on the whole scheme; only its test tuple
is chosen at the generic point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {M K : ModSh.{0,0,0} X.𝒪} {d : ℕ}

/-- Convert the right tensor factor of the output into a fresh covector slot. -/
def evaluateLast (hM : M.VB)
    (φ : ModSh.Multi (fun _ : Fin d => cotDual hM) (K.tensor M)) :
    ModSh.Multi (fun _ : Fin (d+1) => cotDual hM) K where
  stalk x := MultilinearMap.uncurryRight (M := fun _ : Fin (d+1) => cotDual hM x)
    ((contractRight K hM x).compMultilinearMap (φ x))
  good := by
    refine Sheets.map_of_regAt fun x v hv => ?_
    have hi := φ.regAt (v := fun i y => v y i.castSucc)
      (fun i => ModSh.regAt_pi_iff.mp hv i.castSucc)
    exact (contractRight K hM).good.regAt hi (ModSh.regAt_pi_iff.mp hv (Fin.last d))

theorem evaluateLast_snoc (hM : M.VB)
    (φ : ModSh.Multi (fun _ : Fin d => cotDual hM) (K.tensor M)) (x : X)
    (v : Fin d → cotDual hM x) (w : cotDual hM x) :
    evaluateLast hM φ x (Fin.snoc (α := fun _ : Fin (d+1) => cotDual hM x) v w) =
      contractRight K hM x (φ x v) w := by
  let u := Fin.snoc (α := fun _ : Fin (d+1) => cotDual hM x) v w
  change contractRight K hM x (φ x (Fin.init u)) (u (Fin.last d)) = _
  unfold u
  rw [Fin.init_snoc, Fin.snoc_last]

variable [IsIntegral X]
local notation "η" => genericPoint X

/-- A regular tensor with arbitrary coefficients can be detected by a tuple
of covectors. Each new covector is chosen after evaluating the previous slots. -/
theorem power_evaluation_section (hM : M.VB)
    (s : (K.tensor (power M d)).Raw)
    (hs : (K.tensor (power M d)).RegOn Set.univ s) (hn : s η ≠ 0) :
    ∃ φ : ModSh.Multi (fun _ : Fin d => cotDual hM) K, ∃ v, φ η v ≠ 0 := by
  induction d generalizing K with
  | zero =>
    let φ : ModSh.Multi (fun _ : Fin 0 => cotDual hM) K := {
      stalk := fun x => MultilinearMap.constOfIsEmpty (X.𝒪 x) _ (K.tensorRid x (s x))
      good := Sheets.map_of_regAt fun x _ _ => K.tensorRid.toHom.regAt (hs (Set.mem_univ x)) }
    exact ⟨φ, fun i => Fin.elim0 i, (K.tensorRid η).map_ne_zero_iff.mpr hn⟩
  | succ d ih =>
    let e := (K.tensorAssoc M (power M d)).symm
    obtain ⟨φ, v, hv⟩ := ih (K := K.tensor M) (fun y => e y (s y))
      (fun _ hy => e.toHom.regAt (hs hy)) ((e η).map_ne_zero_iff.mpr hn)
    obtain ⟨w, hw⟩ := contractRight_detects (K := K) hM hv
    refine ⟨evaluateLast hM φ, Fin.snoc (α := fun _ : Fin (d+1) => cotDual hM η) v w, ?_⟩
    rw [evaluateLast_snoc]
    exact hw

/-- A generically nonzero line map into an ordinary tensor power gives a
regular inverse-line-valued form, nonzero on some (not necessarily constant) tuple. -/
theorem power_evaluation (hM : M.VB) {H : X.Line} {m : ℕ}
    (f : H.toMod.Hom (power M m)) (hf : f η (1 : X.𝒪 η) ≠ 0) :
    ∃ ψ : ModSh.Multi (fun _ : Fin m => cotDual hM) (H⁻¹).toMod, ∃ v, ψ η v ≠ 0 := by
  let e := ((power M m).tensorTwist H⁻¹).symm
  exact power_evaluation_section (K := (H⁻¹).toMod) (d := m) hM
    (fun y => e y (ModSh.lineCoeff f y))
    (fun _ hy => e.toHom.regAt (ModSh.twRegOn_lineCoeff f hy))
    ((e η).map_ne_zero_iff.mpr hf)

#print axioms evaluateLast
#print axioms evaluateLast_snoc
#print axioms power_evaluation_section
#print axioms power_evaluation
end Positive.Active.Deng
end
