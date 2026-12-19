import PositiveNode
import GaloisMatchField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

def GaloisStable (K : IntermediateField ℚ ℂ) (f : Eqns k) : Prop :=
  ∀ σ : GK K, ∀ x ∈ points f, (fun j => σ.val (x j)) ∈ points f

def galoisCut (σ : GK K) (f : Eqns k) : Eqns k :=
  f ++ f.map (MvPolynomial.map σ.val.symm.toRingHom)

theorem conjugate_eval {L : Type} [Field L] (σ : L ≃+* L) (x : Fin k → L)
    (p : MvPolynomial (Fin k) L) :
    σ (aeval x (MvPolynomial.map σ.symm.toRingHom p)) =
      aeval (fun j => σ (x j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, aeval_C, aeval_C]
    exact σ.apply_symm_apply a
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X,
      aeval_X, map_mul, aeval_X]

theorem mem_galoisCut (σ : GK K) (f : Eqns k) (x : Fin k → qbar) :
    x ∈ points (galoisCut σ f) ↔ x ∈ points f ∧ (fun j => σ.val (x j)) ∈ points f := by
  have e (p : MvPolynomial (Fin k) qbar) :
      aeval x (MvPolynomial.map σ.val.symm.toRingHom p) = 0 ↔
        aeval (fun j => σ.val (x j)) p = 0 := by
    have he : σ.val (aeval x (MvPolynomial.map σ.val.symm.toRingHom p)) =
        aeval (fun j => σ.val (x j)) p := conjugate_eval σ.val.toRingEquiv x p
    rw [← he]
    exact (map_eq_zero_iff σ.val σ.val.injective).symm
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp =>
      (e p).mp (h _ (List.mem_append_right _ (List.mem_map_of_mem hp)))⟩
  · rintro ⟨hx, hy⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hx p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (e q).mpr (hy q hq)

theorem coordinates_galois (σ : GK K) (z : Spec (CommRingCat.of qbar) ⟶ D.U) :
    coordinates T (Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ z) =
      fun j => σ.val (coordinates T z j) := by
  funext j
  unfold coordinates
  rw [coord_pre]
  rfl

theorem galoisCut_valid {f : Eqns k} (hf : Valid T b f) (σ : GK K) :
    Valid T b (galoisCut σ f) := by
  constructor
  · exact fun x hx => hf.1 x ((mem_galoisCut σ f x).mp hx).1
  intro V a _ _ δ F
  have hu : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ jointBase K ≫ b =
      jointBase K ≫ b := by
    rw [← Category.assoc, show Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ jointBase K =
      jointBase K from galois_match_base K σ]
  have h := hf.2 δ (F.restrict _ hu)
  rw [F.anchor_pull, coordinates_galois] at h
  exact (mem_galoisCut σ f _).mpr ⟨hf.2 δ F, h⟩

theorem galois_strict {f : Eqns k} (hf : Valid T b f) (hn : ¬ GaloisStable K f) :
    ∃ σ : GK K, Valid T b (galoisCut σ f) ∧ points (galoisCut σ f) ⊂ points f := by
  unfold GaloisStable at hn
  push Not at hn
  obtain ⟨σ, x, hx, hσ⟩ := hn
  exact ⟨σ, galoisCut_valid T b hf σ,
    fun y hy => ((mem_galoisCut σ f y).mp hy).1,
    fun h => hσ ((mem_galoisCut σ f x).mp (h hx)).2⟩

#print axioms galoisCut_valid
#print axioms galois_strict
end
end Positive
