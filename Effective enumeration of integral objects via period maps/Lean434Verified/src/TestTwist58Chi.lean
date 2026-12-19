import TestKlt56Euler
import OAI.NumberTheory.Transcendence.Geo.QC.CompareResolution
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! Intrinsic coherent Euler characteristic. The telescoping argument below
extends `TestKltGeometry44Euler` to arbitrary projective complex schemes,
with the integer convention of `TestKlt56Euler`. -/
variable (π : X ⟶ Sp ℂ) {M N Q : ModSh.{0,0,0} X.𝒪}

def chi (M : ModSh.{0,0,0} X.𝒪) : ℤ :=
  letI := M.scalar π.spSections
  ∑ᶠ i : ℕ, (-1 : ℤ)^i * (finrank ℂ (M.H i) : ℤ)

lemma chi_self : chi π X.𝒪.self = Positive.TheoremSix.Klt56.euler π := rfl

lemma projective (p : Y ⟶ X) [IsFinite p] [IsProjective π] : IsProjective (p ≫ π) := by
  have := IsProjective.isProper π
  obtain ⟨L,h⟩ := IsProjective.exists_isAmple π
  exact (h.pull_affine p).isProjective _

lemma chi_iso (f : M.Hom N) (hf : ∀ x, Bijective (f x)) : chi π M = chi π N := by
  let := M.scalar π.spSections
  let := N.scalar π.spSections
  unfold chi
  congr 1
  funext i
  rw [(LinearEquiv.ofBijective (f.HLinear π.spSections i) (f.bijective_H hf i)).finrank_eq]

lemma chi_push (p : Y ⟶ X) [IsFinite p] {P : ModSh.{0,0,0} Y.𝒪} (hP : P.QC) :
    chi π (p.map𝒪.pushMod P) = chi (p ≫ π) P := by
  let := (p.map𝒪.pushMod P).scalar π.spSections
  let := P.scalar (p ≫ π).spSections
  have he : p.map𝒪.LiesOver (RingHom.id ℂ) π.spSections (p ≫ π).spSections :=
    (p.comp_spSections π).symm
  unfold chi
  congr 1
  funext i
  let g := (p.map𝒪.counitMod P).HLinear he i
  have bg := (p.map𝒪.isPush_counitMod P).bijective_H_affine hP i
  rw [(LinearEquiv.ofBijective g bg).finrank_eq]

private def dim (M : ModSh.{0,0,0} X.𝒪) (i : ℤ) : ℤ :=
  letI := M.scalar π.spSections
  finrank ℂ (M.H i)

variable [IsProjective π]
private lemma cutoff (hM : M.FP) : ∀ᶠ n : ℕ in atTop,
    chi π M = ∑ i ∈ Finset.range n, (-1 : ℤ)^i * dim π M i := by
  let := M.scalar π.spSections
  obtain ⟨a, ha⟩ := (QC.finite_projective π hM).above
  filter_upwards [eventually_ge_atTop (a.toNat+1)] with n hn
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! h
  have : Subsingleton (M.H i) := ha i (by omega)
  exact hi (by simp [Module.finrank_zero_of_subsingleton])

private lemma ranks {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module.Finite ℂ B]
    (a : A →ₗ[ℂ] B) (b : B →ₗ[ℂ] C) (h : Function.Exact a b) :
    (finrank ℂ B : ℤ) = finrank ℂ ↥(LinearMap.range a) + (finrank ℂ ↥(LinearMap.range b) : ℤ) := by
  rw [← LinearMap.exact_iff.mp h, add_comm, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]

lemma chi_add {f : M.Hom N} {g : N.Hom Q} (e : ShortExact f g)
    (hm : M.FP) (hn : N.FP) (hq : Q.FP) : chi π N = chi π M + chi π Q := by
  let := M.scalar π.spSections
  let := N.scalar π.spSections
  let := Q.scalar π.spSections
  have hm' := QC.finite_projective π hm
  have hn' := QC.finite_projective π hn
  have hq' := QC.finite_projective π hq
  let r (i : ℤ) : ℤ := finrank ℂ ↥(LinearMap.range (e.connLinear π.spSections (sub_add_cancel i 1)))
  have step (i : ℤ) : dim π M i + dim π Q i - dim π N i = r i + r (i+1) := by
    have : Module.Finite ℂ (M.H i) := hm'.finite i
    have : Module.Finite ℂ (N.H i) := hn'.finite i
    have : Module.Finite ℂ (Q.H i) := hq'.finite i
    have a := ranks (e.connLinear π.spSections (sub_add_cancel i 1)) (f.HLinear π.spSections i) (e.les.left _)
    have b := ranks (f.HLinear π.spSections i) (g.HLinear π.spSections i) (e.les.mid i)
    have c := ranks (g.HLinear π.spSections i) (e.connLinear π.spSections (i := i) rfl) (e.les.right _)
    have rr : r (i+1) = (finrank ℂ ↥(LinearMap.range (e.connLinear π.spSections (i := i) rfl)) : ℤ) := by
      unfold r
      have aux (j : ℤ) (h : j + 1 = i + 1) :
          LinearMap.range (e.connLinear π.spSections h) = LinearMap.range (e.connLinear π.spSections (i := i) rfl) := by
        have : j = i := by omega
        subst j; rfl
      rw [aux]
    rw [rr]
    unfold dim r
    rw [a,b,c]
    ring
  have rz : r 0 = 0 := by
    have : Subsingleton (Q.H (0 - 1)) := Q.H_neg (by decide)
    have z : (e.connLinear π.spSections (sub_add_cancel 0 1)) = 0 := Subsingleton.elim _ _
    unfold r
    rw [z, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (-1 : ℤ)^i * (dim π M i + dim π Q i - dim π N i)) =
      -(-1 : ℤ)^n * r n := by
    induction n with
    | zero => simp [rz]
    | succ n ih => rw [Finset.sum_range_succ,ih,step,pow_succ,Nat.cast_succ]; ring
  obtain ⟨k,hk⟩ := hm'.above
  obtain ⟨n,hmn,hnn,hqn,hl⟩ := ((cutoff π hm).and ((cutoff π hn).and
    ((cutoff π hq).and (eventually_ge_atTop (k.toNat+1))))).exists
  have : Subsingleton (M.H n) := hk n (by omega)
  have hu : r n = 0 := by
    unfold r
    simp [Module.finrank_zero_of_subsingleton]
  have h := tel n
  simp only [hu,mul_zero,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  rw [hmn,hnn,hqn]
  exact (sub_eq_zero.mp h).symm

#print axioms chi_add
#print axioms chi_push
end Q478.Twist58
