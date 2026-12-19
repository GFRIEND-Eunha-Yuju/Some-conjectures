import TestKltGeometry44Divisor
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof

/-!
# Euler characteristic on the actual projective embedding

Use the cohomology of coherent sheaves, including the connecting maps in
positive degree. Multiplication by a coordinate need not be injective.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.QC OAI.NumberTheory.Transcendence.ModSh
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Twists
open Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
namespace Euler
variable {J : Type} [Finite J]
local notation "α" => planeSections ℂ J
local notation "T" => twistLine ℂ J
variable {M N Q : ModSh.{0,0,0} (Plane.space ℂ J).𝒪}

private lemma ranks {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module.Finite ℂ B]
    (a : A →ₗ[ℂ] B) (b : B →ₗ[ℂ] C) (h : Function.Exact a b) :
    (finrank ℂ B : ℚ) = finrank ℂ ↥(LinearMap.range a) + (finrank ℂ ↥(LinearMap.range b) : ℚ) := by
  rw [← LinearMap.exact_iff.mp h, add_comm, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]

private def dim (M : ModSh.{0,0,0} (Plane.space ℂ J).𝒪) (i : ℤ) : ℚ :=
  let := M.scalar α
  finrank ℂ (M.H i)

def chi (M : ModSh.{0,0,0} (Plane.space ℂ J).𝒪) : ℚ :=
  ∑ i ∈ Finset.range (Nat.card J + 1), (-1 : ℚ) ^ i * dim M i

set_option maxHeartbeats 2600000 in
private lemma add {f : M.Hom N} {g : N.Hom Q} (e : ShortExact f g)
    (hm : M.FP) (hn : N.FP) (hq : Q.FP) : chi N = chi M + chi Q := by
  let := M.scalar α
  let := N.scalar α
  let := Q.scalar α
  have hm' := Plane.finiteFor ℂ J hm
  have hn' := Plane.finiteFor ℂ J hn
  have hq' := Plane.finiteFor ℂ J hq
  let r (i : ℤ) : ℚ := finrank ℂ ↥(LinearMap.range (e.connLinear α (sub_add_cancel i 1)))
  have step (i : ℤ) : dim M i + dim Q i - dim N i = r i + r (i+1) := by
    have : Module.Finite ℂ (M.H i) := hm'.finite i
    have : Module.Finite ℂ (N.H i) := hn'.finite i
    have : Module.Finite ℂ (Q.H i) := hq'.finite i
    have a := ranks (e.connLinear α (sub_add_cancel i 1)) (f.HLinear α i) (e.les.left _)
    have b := ranks (f.HLinear α i) (g.HLinear α i) (e.les.mid i)
    have c := ranks (g.HLinear α i) (e.connLinear α (i := i) rfl) (e.les.right _)
    have rr : r (i+1) = (finrank ℂ ↥(LinearMap.range (e.connLinear α (i := i) rfl)) : ℚ) := by
      unfold r
      have aux (j : ℤ) (h : j + 1 = i + 1) :
          LinearMap.range (e.connLinear α h) = LinearMap.range (e.connLinear α (i := i) rfl) := by
        have : j = i := by omega
        subst j; rfl
      rw [aux]
    rw [rr]
    unfold dim r
    rw [a,b,c]
    ring
  have rz : r 0 = 0 := by
    have : Subsingleton (Q.H (0 - 1)) := Q.H_neg (by decide)
    have z : (e.connLinear α (sub_add_cancel 0 1)) = 0 := Subsingleton.elim _ _
    unfold r
    rw [z, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have high (j : ℤ) (hj : (Nat.card J : ℤ) ≤ j) : r j = 0 := by
    have : Subsingleton (M.H j) := (Plane.good_qc hm.qc).vanish j hj
    have z : (e.connLinear α (sub_add_cancel j 1)) = 0 := Subsingleton.elim _ _
    unfold r
    rw [z, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hu := high (↑(Nat.card J + 1 : ℕ)) (by omega)
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (-1 : ℚ)^i * (dim M i + dim Q i - dim N i)) =
      -(-1 : ℚ)^n * r n := by
    induction n with
    | zero => simp [rz]
    | succ n ih => rw [Finset.sum_range_succ,ih,step,pow_succ,Nat.cast_succ]; ring
  have h := tel (Nat.card J+1)
  simp only [hu,mul_zero,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  exact (sub_eq_zero.mp h).symm

private lemma diff (hm : M.FP) (f : M.Hom (M.twist T)) (n : ℕ) :
    chi (M.twist (T ^ (n+1))) - chi (M.twist (T ^ n)) =
      chi (f.range.quotient.twist (T ^ n)) - chi (f.ker.mod.twist (T ^ n)) := by
  have := Plane.locally_noetherian ℂ J
  have hn := hm.twist T
  have hr := FP.of_injective f.range.subtype f.range.subtype_injective
    (ModSh.QC.range f hm.qc hn.qc) hn
  let g := f.codRestrict f.range (fun _ x => ⟨x,rfl⟩)
  have e : ShortExact f.ker.subtype g := by
    refine ⟨f.ker.subtype_injective,?_,?_⟩
    · intro x y
      change g x y = 0 ↔ _
      rw [← Subtype.val_inj]
      exact ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.2⟩
    · rintro x ⟨_,y,rfl⟩
      exact ⟨y,rfl⟩
  let L := T ^ n
  have a : ShortExact (f.ker.subtype.twist L) (g.twist L) := ⟨e.inj,e.exact,e.surj⟩
  have b : ShortExact (f.range.subtype.twist L) (f.range.mkQ.twist L) :=
    ⟨f.range.shortExact.inj,f.range.shortExact.exact,f.range.shortExact.surj⟩
  have A := add a ((FP.ker f hm hn.qc).twist L) (hm.twist L) (hr.twist L)
  have B := add b (hr.twist L) (hn.twist L) ((FP.coker f hm.qc hn).twist L)
  rw [pow_succ,← ModSh.twist_twist,B,A]
  ring
private def mult (M : ModSh.{0,0,0} (Plane.space ℂ J).𝒪) (i : J) : M.Hom (M.twist T) :=
  M.smulMap _ (PSpace.reg_relX (Sp ℂ) i)

omit [Finite J] in
private lemma kills (M : ModSh.{0,0,0} (Plane.space ℂ J).𝒪) (i : J)
    (x : ↥(Plane.space ℂ J)) (h : x ∈ PSpace.relChart (Sp ℂ) i ∨ Subsingleton (M x)) :
    Subsingleton ((mult M i).ker.mod x) ∧ Subsingleton ((mult M i).range.quotient x) := by
  have b : Function.Bijective ((mult M i) x) := by
    change Function.Bijective (fun y : M x => PSpace.relX (Sp ℂ) i x • y)
    rcases h with h|h
    · exact ((PSpace.isUnit_relX (Sp ℂ) i x).mpr h).smul_bijective
    · exact ⟨fun _ _ _ => h.elim _ _,fun y => ⟨y,h.elim _ _⟩⟩
  exact ⟨Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr b.1),
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr b.2)⟩

omit [Finite J] in
private lemma chi_zero (h : ∀ x, Subsingleton (M x)) : chi M = 0 := by
  have e : ModSh.Hom.id M = 0 := by ext x y; exact (h x).elim _ _
  apply Finset.sum_eq_zero
  intro i hi
  have q := congrArg (fun f : M.Hom M => f.H i) e
  simp only [ModSh.Hom.id_H,ModSh.Hom.zero_H] at q
  have : Subsingleton (M.H i) := ⟨fun a b => by
    change AddMonoidHom.id _ a = AddMonoidHom.id _ b
    rw [q]; rfl⟩
  simp [dim,Module.finrank_zero_of_subsingleton]

open private discrete_primitive from TestKltGeometry44

private lemma polynomial_on (s : Finset J) (hm : M.FP)
    (outside : ∀ x, (∀ i ∈ s, x ∉ PSpace.relChart (Sp ℂ) i) → Subsingleton (M x)) :
    ∃ H : Polynomial ℚ, ∀ n : ℕ, H.eval (n : ℚ) = chi (M.twist (T^n)) := by
  classical
  have := Plane.locally_noetherian ℂ J
  induction s using Finset.induction_on generalizing M with
  | empty =>
    exact ⟨0,fun n => by rw [Polynomial.eval_zero,chi_zero (M := M.twist (T^n))
      (fun x => outside x (by simp))]⟩
  | @insert i s _ ih =>
    let f := mult M i
    have z (x) (hx : ∀ j ∈ s, x ∉ PSpace.relChart (Sp ℂ) j) :
        Subsingleton (f.ker.mod x) ∧ Subsingleton (f.range.quotient x) := by
      apply kills
      exact or_iff_not_imp_left.mpr fun e => outside x (fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact e
        · exact hx j hj)
    obtain ⟨A,a⟩ := ih (FP.ker f hm (hm.twist _).qc) (fun x h => (z x h).1)
    obtain ⟨B,b⟩ := ih (FP.coker f hm.qc (hm.twist _)) (fun x h => (z x h).2)
    obtain ⟨U,hu⟩ := discrete_primitive (B-A)
    refine ⟨U + Polynomial.C (chi M - U.eval 0),fun n => ?_⟩
    simp only [Polynomial.eval_add,Polynomial.eval_C]
    induction n with
    | zero => simp [ModSh.twist_one]
    | succ n ih =>
      rw [Nat.cast_succ,add_comm (n : ℚ) 1,hu,Polynomial.eval_sub,b,a,← diff hm f]
      linarith

/-- The Euler polynomial holds down to degree zero, including non-regular
coordinate cuts. In high degrees its values count genuine global sections. -/
theorem polynomial (hm : M.FP) :
    ∃ H : Polynomial ℚ, H.eval 0 = chi M ∧
      ∀ᶠ n : ℕ in atTop,
        let W := M.twist (T^n)
        letI := Module.compHom W.Sections α
        H.eval (n : ℚ) = (finrank ℂ W.Sections : ℚ) := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨H,hH⟩ := polynomial_on Finset.univ hm (by
    intro x hx
    obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp ℂ) x
    exact False.elim (hx i (Finset.mem_univ _) hi))
  refine ⟨H, by simpa [ModSh.twist_one] using hH 0,?_⟩
  filter_upwards [vanishing_space hm] with n hn
  let W := M.twist (T ^ n)
  let := W.scalar α
  let := Module.compHom W.Sections α
  rw [hH,chi,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp only [pow_zero,one_mul,Nat.cast_zero]
    unfold dim
    exact congrArg (Nat.cast : ℕ → ℚ) (W.hZeroLinear α).finrank_eq.symm
  · intro i _ hi
    have : Subsingleton (W.H i) := hn i (by omega)
    simp [dim,Module.finrank_zero_of_subsingleton]

#print axioms polynomial
end Euler
end Positive.TheoremSix.KltDescent
