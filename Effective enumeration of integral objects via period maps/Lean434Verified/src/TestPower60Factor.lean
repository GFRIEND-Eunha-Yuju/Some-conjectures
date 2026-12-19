import OAI.NumberTheory.Transcendence.Geo.QC.Projective

/-! # A power cut without a non-zero-divisor hypothesis

The coimage, not the source, injects. This distinction matters for iterated
cuts: after the first equation every remaining equation may be a zero divisor. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {Z : Scheme.{0}} {M : ModSh.{0,0,0} Z.𝒪}

lemma coimage_exact (u : M.Hom M) : ShortExact (u.ker.liftQ u le_rfl) u.range.mkQ where
  inj x := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := u.ker.mkQ_surjective x y
    change u x a = 0 at hy
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  exact x := by
    intro y
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨u.ker.mkQ x a,rfl⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := u.ker.mkQ_surjective x b
      exact ⟨a,rfl⟩
  surj := u.range.mkQ_surjective

lemma factor_coimage (u v w : M.Hom M) (h : u.ker ≤ v.ker) (e : w.comp v = u) :
    w.comp (u.ker.liftQ v h) = u.ker.liftQ u le_rfl := by
  ext x : 2
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := u.ker.mkQ_surjective x y
  exact congrArg (fun z : M.Hom M ↦ z x a) e

/-- A class disappearing on the high cut is divisible on the *original*
cohomology. No derived base-change assertion is made. -/
theorem high_divisible {A : Type} [CommRing A] (f : Z ⟶ Sp A) (s : A) (n k : ℕ)
    (station : ∀ x : Z, ∀ y : M x, (M.smulEnd (f.spSections s ^ (n+k))) x y = 0 →
      (M.smulEnd (f.spSections s ^ k)) x y = 0) (j : ℤ) (a : M.H j) :
    letI := M.scalar f.spSections
    let u := M.smulEnd (f.spSections (s ^ (n+k)))
    u.range.mkQ.H j a = 0 → ∃ b : M.H j, a = (s ^ n) • b := by
  let := M.scalar f.spSections
  let u := M.smulEnd (f.spSections (s ^ (n+k)))
  let v := M.smulEnd (f.spSections s ^ k)
  let w := M.smulEnd (f.spSections (s ^ n))
  have h : u.ker ≤ v.ker := by
    unfold u v
    rw [map_pow]
    exact fun x _ hx ↦ station x _ hx
  have e : w.comp v = u := by
    unfold u v w
    rw [map_pow,map_pow,pow_add]
    ext x : 2
    apply LinearMap.ext
    intro y
    exact (mul_smul _ _ _).symm
  change u.range.mkQ.H j a = 0 → ∃ b : M.H j, a = (s ^ n) • b
  intro hzero
  obtain ⟨b,hb⟩ := ((coimage_exact u).les.mid j a).mp hzero
  refine ⟨(u.ker.liftQ v h).H j b,?_⟩
  rw [← M.smulEnd_H f.spSections,← AddMonoidHom.comp_apply,← ModSh.Hom.comp_H,
    factor_coimage u v w h e]
  exact hb.symm

#print axioms coimage_exact
#print axioms factor_coimage
#print axioms high_divisible
end Q478.Power60
