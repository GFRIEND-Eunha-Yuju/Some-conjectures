import TestTwist58Dev
import TestTwist58Copies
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

/-! Reduction to sheaves pushed forward along the given cover. The defect
is additive and vanishes on each pushforward by the degree induction. Its
value on a finite sum is an integer multiple, so no division is needed. -/
variable (π : X ⟶ Sp ℂ) [IsProjective π] (f : Y ⟶ X) [IsFinite f] [Etale f]
    (n : ℕ) {M : ModSh.{0,0,0} X.𝒪}

def defect (M : ModSh.{0,0,0} X.𝒪) : ℤ :=
  chi (f ≫ π) (f.map𝒪.pullMod M) - (n : ℤ) * chi π M

lemma defect_add : IsAdd (defect π f n) := by
  have := projective π f
  intro A B C a b e ha hb hc
  have u := f.map𝒪.isBC_unitMod A
  have v := f.map𝒪.isBC_unitMod B
  have w := f.map𝒪.isBC_unitMod C
  have t := e.baseChange (φ := f.map𝒪) (fun y => AlgebraicGeometry.Flat.stalkMap f y) u v w
  unfold defect
  rw [chi_add π e ha hb hc, chi_add (f ≫ π) t (u.fp ha) (v.fp hb) (w.fp hc)]
  ring

lemma chi_copies (hm : M.FP) (k : ℕ) :
    chi π (ModSh.pi (fun _ : Fin k => M)) = (k : ℤ) * chi π M := by
  let := M.scalar π.spSections
  let := (ModSh.pi (fun _ : Fin k => M)).scalar π.spSections
  unfold chi
  rw [mul_finsum]
  apply finsum_congr
  intro i
  have : Module.Finite ℂ (M.H i) := (QC.finite_projective π hm).finite i
  rw [(ModSh.piHLinear (fun _ : Fin k => M) π.spSections i).finrank_eq, Module.finrank_pi_fintype]
  simp
  ring

omit [Etale f] in
lemma defect_copies (hm : M.FP) (k : ℕ) :
    defect π f n (ModSh.pi (fun _ : Fin k => M)) = (k : ℤ) * defect π f n M := by
  have := projective π f
  let v := Map.piMap (fun _ : Fin k => f.map𝒪.unitMod M)
  have hv : v.IsBC := fun y => IsBC.pi (fun _ : Fin k => f.map𝒪.isBC_unitMod M y)
  unfold defect
  rw [chi_iso _ v.fromPull (v.isBC_iff_bijective_fromPull.mp hv),
    chi_copies (f ≫ π) ((f.map𝒪.isBC_unitMod M).fp hm) k, chi_copies π hm k]
  ring

lemma defect_of_push [AlgebraicGeometry.Surjective f]
    (hpush : ∀ N : ModSh.{0,0,0} Y.𝒪, N.FP → defect π f n (f.map𝒪.pushMod N) = 0)
    (hm : M.FP) : defect π f n M = 0 := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  refine devissage _ (defect_add π f n) ?_ hm
  intro D hd x
  obtain ⟨k,hk,⟨e⟩⟩ := stalkCopies f hd.qc x
  have ht := (f.map𝒪.isBC_unitMod D).fp hd
  refine ⟨_,_,ht.pushMod f, fpCopies hd k,?_,⟨e⟩,?_⟩
  · intro y hy
    obtain ⟨j,_,⟨u⟩⟩ := stalkCopies f hd.qc y
    exact ⟨u.injective.subsingleton,inferInstanceAs (Subsingleton (Fin k → D y))⟩
  · intro h
    rw [hpush _ ht,defect_copies π f n hd k] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

#print axioms defect_of_push
end Q478.Twist58
