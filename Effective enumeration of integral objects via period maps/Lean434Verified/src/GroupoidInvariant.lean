import GenericQuotient
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Affine groupoid invariants

For an atlas with finite étale source, use a finite free module containing
the arrow algebra as a summand. Precomposition of arrows identifies the two
fibers, hence the padded characteristic polynomial has invariant coefficients.
The affine quotient is integral and surjective. Finite type over an affine base
promotes it to a finite morphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration
open Polynomial TensorProduct

namespace Positive.Active.GroupoidInvariant
universe u

set_option maxHeartbeats 1600000

section Padded
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {n : ℕ}

/-- Extend multiplication by zero on the complementary summand of a free module. -/
def padded (p : (Fin n → B) →ₗ[B] A) (i : A →ₗ[B] (Fin n → B)) (a : A) :
    Module.End B (Fin n → B) := i ∘ₗ (Algebra.lmul B A a) ∘ₗ p

/-- This also works for summands of variable rank. The zero summand may change
under transport, so use the cyclic identity for square matrices. -/
theorem padded_congr {Q : Type u} [CommRing Q] [Algebra B Q]
    {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)} (hp : p ∘ₗ i = LinearMap.id)
    {q : (Fin n → B) →ₗ[B] Q} {j : Q →ₗ[B] (Fin n → B)} (hq : q ∘ₗ j = LinearMap.id)
    (e : A ≃ₐ[B] Q) (a : A) :
    (padded p i a).charpoly = (padded q j (e a)).charpoly := by
  let x := j ∘ₗ e.toLinearMap ∘ₗ p
  let y := i ∘ₗ e.symm.toLinearMap ∘ₗ (Algebra.lmul B Q (e a)) ∘ₗ q
  have hi (u : A) : p (i u) = u := DFunLike.congr_fun hp u
  have hj (u : Q) : q (j u) = u := DFunLike.congr_fun hq u
  have h1 : y ∘ₗ x = padded p i a := by
    apply LinearMap.ext
    intro v
    change i (e.symm (e a * q (j (e (p v))))) = i (a * p v)
    rw [hj, ← map_mul, e.symm_apply_apply]
  have h2 : x ∘ₗ y = padded q j (e a) := by
    apply LinearMap.ext
    intro v
    change j (e (p (i (e.symm (e a * q v))))) = j (e a * q v)
    rw [hi, e.apply_symm_apply]
  let b := Pi.basisFun B (Fin n)
  rw [← h1, ← h2, ← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix (x ∘ₗ y) b,
    LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, Matrix.charpoly_mul_comm]

/-- Cayley–Hamilton on the summand containing `1`. -/
theorem padded_root {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)}
    (hp : p ∘ₗ i = LinearMap.id) (a : A) : aeval a (padded p i a).charpoly = 0 := by
  let L := padded p i a
  have hi (u : A) : p (i u) = u := DFunLike.congr_fun hp u
  have he (w : B[X]) : (aeval L w) (i 1) = i (aeval a w) := by
    induction w using Polynomial.induction_on with
    | C b => simp [Algebra.algebraMap_eq_smul_one]
    | add w v hw hv => simp [hw, hv]
    | monomial n b h =>
      rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C b) X, mul_assoc, map_mul,
          aeval_X, Module.End.mul_apply, h, map_mul (aeval a) X, aeval_X]
      change i (a * p (i _)) = _
      rw [hi]
  have H := congrArg p (he L.charpoly)
  rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero, hi] at H
  exact H.symm
end Padded

section BC
variable {B A C P : Type u} [CommRing B] [CommRing A] [CommRing C] [CommRing P] [Algebra C P]

/-- The universal property of the affine fiber, with one fixed structure map. -/
structure IsFiber (s : B →+* A) (r : B →+* C) (u : A →+* P) : Prop where
  square : u.comp s = (algebraMap C P).comp r
  desc : ∀ {T : Type u} [CommRing T] [Algebra C T] (v : A →+* T),
    v.comp s = (algebraMap C T).comp r → ∃! f : P →ₐ[C] T, f.toRingHom.comp u = v

variable [Algebra B A] [Algebra B C]

lemma tensorFiber : IsFiber (algebraMap B A) (algebraMap B C)
    (Algebra.TensorProduct.includeRight : A →ₐ[B] C ⊗[B] A).toRingHom where
  square := by
    ext b
    exact (Algebra.TensorProduct.includeRight.commutes b).trans
      (IsScalarTower.algebraMap_apply B C (C ⊗[B] A) b)
  desc := by
    intro T _ _ v hv
    let : Algebra B T := ((algebraMap C T).comp (algebraMap B C)).toAlgebra
    let : IsScalarTower B C T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let w : A →ₐ[B] T := { v with commutes' := fun b => DFunLike.congr_fun hv b }
    let F := Algebra.TensorProduct.lift (Algebra.ofId C T) w (fun _ _ => Commute.all _ _)
    have hF : F.toRingHom.comp (Algebra.TensorProduct.includeRight :
        A →ₐ[B] C ⊗[B] A).toRingHom = v := by
      ext a
      change F (1 ⊗ₜ[B] a) = v a
      simp only [F, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    refine ⟨F, hF, ?_⟩
    intro g hg
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · exact AlgHom.ext fun a => DFunLike.congr_fun (hg.trans hF.symm) a

end BC

section Transport
variable {B A C : Type u} [CommRing B] [CommRing A] [CommRing C] [Algebra B A] {n : ℕ}

/-- Package the two possible base changes separately. Only the scalar action of `C`
on the new algebra remains visible, even when `C` and `A` are the same ring. -/
lemma padded_baseChange (r : B →+* C) {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)}
    (hp : p ∘ₗ i = LinearMap.id) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra C P) (u : A →+* P),
      IsFiber (algebraMap B A) r u ∧
      ∃ (q : (Fin n → C) →ₗ[C] P) (j : P →ₗ[C] (Fin n → C)), q ∘ₗ j = LinearMap.id ∧
        ∀ a : A, (padded p i a).charpoly.map r = (padded q j (u a)).charpoly := by
  let : Algebra B C := r.toAlgebra
  let e := ((Pi.basisFun B (Fin n)).baseChange C).equiv (Pi.basisFun C (Fin n)) (Equiv.refl _)
  refine ⟨C ⊗[B] A, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom,
    tensorFiber, (p.baseChange C) ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ (i.baseChange C), ?_, ?_⟩
  · have hh : (p.baseChange C) ∘ₗ (i.baseChange C) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
    apply LinearMap.ext
    intro v
    change (p.baseChange C) (e.symm (e (i.baseChange C v))) = v
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hh v
  · intro a
    change (padded p i a).charpoly.map (algebraMap B C) = _
    rw [← LinearMap.charpoly_baseChange, ← e.charpoly_conj, LinearEquiv.conj_apply]
    unfold padded
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, Algebra.baseChange_lmul]
    rfl
end Transport

section Atlas
variable {S : Scheme.{u}} {D : Atlas S} {B A : Type u} [CommRing B] [CommRing A]

/-- Coordinates on an affine groupoid in the existing atlas interface. -/
structure Chart (D : Atlas S) (B A : Type u) [CommRing B] [CommRing A] where
  obj : Sp B ≅ D.U
  arr : Sp A ≅ D.R

namespace Chart
variable (d : Chart D B A)
def s : B →+* A := Sp.pre (d.arr.hom ≫ D.s ≫ d.obj.inv)
def t : B →+* A := Sp.pre (d.arr.hom ≫ D.t ≫ d.obj.inv)
def unit : A →+* B := Sp.pre (d.obj.hom ≫ D.unit ≫ d.arr.inv)

lemma map_inj {R T : Type u} [CommRing R] [CommRing T] {f g : R →+* T}
    (h : Sp.map f = Sp.map g) : f = g := by
  simpa only [Sp.pre_map] using congrArg Sp.pre h

@[reassoc (attr := simp)] lemma map_s : Sp.map d.s ≫ d.obj.hom = d.arr.hom ≫ D.s := by
  simp [s, Sp.map_pre]
@[reassoc (attr := simp)] lemma map_t : Sp.map d.t ≫ d.obj.hom = d.arr.hom ≫ D.t := by
  simp [t, Sp.map_pre]

lemma unit_s : d.unit.comp d.s = RingHom.id B := by
  apply map_inj
  simp [unit, s, Sp.map_comp, Sp.map_pre, Sp.map_id]
lemma unit_t : d.unit.comp d.t = RingHom.id B := by
  apply map_inj
  simp [unit, t, Sp.map_comp, Sp.map_pre, Sp.map_id]

lemma source_finite [IsFinite D.s] : d.s.Finite := by
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom d.s)).mp
  change IsFinite (Sp.map d.s)
  rw [s, Sp.map_pre]
  infer_instance
lemma source_etale : d.s.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom d.s)).mp
  change Etale (Sp.map d.s)
  rw [s, Sp.map_pre]
  infer_instance

section Fibers
variable {C P Q : Type u} [CommRing C] [CommRing P] [CommRing Q]
    [Algebra C P] [Algebra C Q]

def arrow (v : A →+* P) : Sp P ⟶ D.R := Sp.map v ≫ d.arr.hom

lemma arrow_inj : Function.Injective (d.arrow (P := P)) := fun _ _ e =>
  map_inj ((cancel_mono d.arr.hom).mp e)

lemma arrow_s (v : A →+* P) : d.arrow v ≫ D.s = Sp.map (v.comp d.s) ≫ d.obj.hom := by
  rw [arrow, Sp.map_comp, Category.assoc, Category.assoc, map_s]
lemma arrow_t (v : A →+* P) : d.arrow v ≫ D.t = Sp.map (v.comp d.t) ≫ d.obj.hom := by
  rw [arrow, Sp.map_comp, Category.assoc, Category.assoc, map_t]

lemma arrow_comp (f : P →+* Q) (v : A →+* P) :
    d.arrow (f.comp v) = Sp.map f ≫ d.arrow v := by simp [arrow, Sp.map_comp]

lemma arrow_base (f : P →ₐ[C] Q) (z : A →+* C) :
    Sp.map f.toRingHom ≫ d.arrow ((algebraMap C P).comp z) =
      d.arrow ((algebraMap C Q).comp z) := by
  have e : f.toRingHom.comp (algebraMap C P) = algebraMap C Q := RingHom.ext f.commutes
  rw [← arrow_comp, ← RingHom.comp_assoc, e]

lemma fiber_lift {r : B →+* C} {u : A →+* P} (hu : IsFiber d.s r u)
    (a : Sp Q ⟶ D.R) (ha : a ≫ D.s = Sp.map ((algebraMap C Q).comp r) ≫ d.obj.hom) :
    ∃ f : P →ₐ[C] Q, Sp.map f.toRingHom ≫ d.arrow u = a := by
  let v := Sp.pre (a ≫ d.arr.inv)
  have hv : d.arrow v = a := by simp [arrow, v, Sp.map_pre]
  have e : v.comp d.s = (algebraMap C Q).comp r := by
    apply map_inj
    apply (cancel_mono d.obj.hom).mp
    rw [← arrow_s, hv, ha]
  obtain ⟨f, hf, -⟩ := hu.desc v e
  exact ⟨f, by rw [← arrow_comp, hf, hv]⟩

lemma fiber_cancel {r : B →+* C} {u : A →+* P} (hu : IsFiber d.s r u)
    (f : P →ₐ[C] Q) (g : Q →ₐ[C] P)
    (h : Sp.map g.toRingHom ≫ Sp.map f.toRingHom ≫ d.arrow u = d.arrow u) :
    g.comp f = AlgHom.id C P := by
  refine (hu.desc u hu.square).unique ?_ rfl
  apply d.arrow_inj
  change d.arrow (g.toRingHom.comp (f.toRingHom.comp u)) = _
  rw [arrow_comp, arrow_comp, h]

private lemma join_eq {W : Scheme.{u}} {a b a' b' : W ⟶ D.R}
    {h : a ≫ D.t = b ≫ D.s} {k : a' ≫ D.t = b' ≫ D.s}
    (e : a = a') (f : b = b') : D.join a b h = D.join a' b' k := by subst a b; rfl

variable [GroupoidLaws D]

private lemma cancel_inv {W : Scheme.{u}} (a b : W ⟶ D.R) (h : a ≫ D.t = b ≫ D.s) :
    D.join (a ≫ D.inv) (D.join a b h) (by simp) = b := by
  refine (GroupoidLaws.assoc (D := D) (a ≫ D.inv) a b (by simp) h).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) b)
  apply join_eq _ rfl
  rw [GroupoidLaws.inverse', ← Category.assoc, h, Category.assoc]

private lemma inv_cancel {W : Scheme.{u}} (a b : W ⟶ D.R) (h : a ≫ D.s = b ≫ D.s) :
    D.join a (D.join (a ≫ D.inv) b (by simp [h])) (by simp) = b := by
  refine (GroupoidLaws.assoc (D := D) a (a ≫ D.inv) b (by simp) (by simp [h])).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) b)
  apply join_eq _ rfl
  rw [GroupoidLaws.inverse, ← Category.assoc, h, Category.assoc]

/-- Precomposition with the universal arrow identifies its two source fibers.
The identification preserves the target and does not require trivial inertia. -/
theorem translation (z : A →+* C) {u : A →+* P} {v : A →+* Q}
    (hu : IsFiber d.s (z.comp d.s) u) (hv : IsFiber d.s (z.comp d.t) v) :
    ∃ e : P ≃ₐ[C] Q, ∀ b : B, e (u (d.t b)) = v (d.t b) := by
  let a := d.arrow ((algebraMap C P).comp z)
  let b := d.arrow ((algebraMap C Q).comp z)
  have ha : a ≫ D.s = d.arrow u ≫ D.s := by
    rw [arrow_s, arrow_s, hu.square, RingHom.comp_assoc]
  have hb : b ≫ D.t = d.arrow v ≫ D.s := by
    rw [arrow_t, arrow_s, hv.square, RingHom.comp_assoc]
  obtain ⟨f, hf⟩ := d.fiber_lift hu (D.join b (d.arrow v) hb) (by
    rw [Atlas.join_s, arrow_s, RingHom.comp_assoc])
  obtain ⟨g, hg⟩ := d.fiber_lift hv (D.join (a ≫ D.inv) (d.arrow u) (by simp [ha])) (by
    rw [Atlas.join_s, Category.assoc, Atlas.inv_s, arrow_t, RingHom.comp_assoc])
  have hfg : f.comp g = AlgHom.id C Q := by
    apply d.fiber_cancel hv
    rw [hg, D.pre_join]
    refine Eq.trans ?_ (cancel_inv b (d.arrow v) hb)
    apply join_eq _ hf
    rw [← Category.assoc, arrow_base]
  have hgf : g.comp f = AlgHom.id C P := by
    apply d.fiber_cancel hu
    rw [hf, D.pre_join]
    refine Eq.trans ?_ (inv_cancel a (d.arrow u) ha)
    exact join_eq (d.arrow_base g z) hg
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_⟩
  have he : (f.toRingHom.comp u).comp d.t = v.comp d.t := by
    apply map_inj
    apply (cancel_mono d.obj.hom).mp
    rw [← arrow_t, ← arrow_t, arrow_comp, hf, Atlas.join_t]
  exact fun x => DFunLike.congr_fun he x
end Fibers

/-- The equalizer of source and target on functions. -/
def invariants : Subring B := d.s.eqLocus d.t

lemma mem_invariants (b : B) : b ∈ d.invariants ↔ d.s b = d.t b := Iff.rfl

def quotientMap : D.U ⟶ Sp d.invariants :=
  d.obj.inv ≫ Sp.map (algebraMap d.invariants B)

lemma quotient_eq : D.s ≫ d.quotientMap = D.t ≫ d.quotientMap := by
  have e : d.s.comp (algebraMap d.invariants B) = d.t.comp (algebraMap d.invariants B) :=
    RingHom.ext (fun b => b.property)
  apply (cancel_epi d.arr.hom).mp
  simpa only [quotientMap, s, t, Sp.map_comp, Sp.map_pre, Category.assoc] using congrArg Sp.map e

section Characteristic
variable [GroupoidLaws D] [Algebra B A] {n : ℕ}

/-- The polynomial associated with any one splitting has invariant coefficients.
The same splitting is used for all inputs and all base changes. -/
theorem charpoly_invariant (hs : algebraMap B A = d.s)
    {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)}
    (hp : p ∘ₗ i = LinearMap.id) (b : B) :
    (padded p i (d.t b)).charpoly.map d.s = (padded p i (d.t b)).charpoly.map d.t := by
  obtain ⟨P, _, _, u, hu, q, j, hq, eq⟩ := padded_baseChange d.s hp
  obtain ⟨Q, _, _, v, hv, w, k, hw, ew⟩ := padded_baseChange d.t hp
  rw [hs] at hu hv
  obtain ⟨e, he⟩ := d.translation (RingHom.id A) hu hv
  rw [eq, ew, padded_congr hq hw e, he]

omit [GroupoidLaws D] in
lemma charpoly_eval (hs : algebraMap B A = d.s)
    {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)}
    (hp : p ∘ₗ i = LinearMap.id) (b : B) :
    (padded p i (d.t b)).charpoly.eval b = 0 := by
  have h := congrArg d.unit (padded_root hp (d.t b))
  have ht : d.unit (d.t b) = b := DFunLike.congr_fun d.unit_t b
  rw [aeval_def, hom_eval₂, hs, d.unit_s, ht, map_zero, eval₂_id] at h
  exact h

/-- No free basis or constant rank for the arrow algebra is assumed. -/
theorem integral_of_projective (hs : algebraMap B A = d.s)
    [Module.Finite B A] [Module.Projective B A] : Algebra.IsIntegral d.invariants B := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' B A
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  refine ⟨fun b => ?_⟩
  have hl : (padded p i (d.t b)).charpoly ∈ Polynomial.lifts (algebraMap d.invariants B) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro m
    have h := congrArg (fun w : A[X] => w.coeff m) (d.charpoly_invariant hs hi b)
    simp only [coeff_map] at h
    exact ⟨⟨_, h⟩, rfl⟩
  obtain ⟨w, hw, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (LinearMap.charpoly_monic _)
  exact ⟨w, hm, by rw [← Polynomial.eval_map, hw, d.charpoly_eval hs hi]⟩
end Characteristic

variable [GroupoidLaws D] [IsFinite D.s]

/-- Finiteness of the source, together with the atlas étaleness, suffices. -/
theorem integral_inclusion : Algebra.IsIntegral d.invariants B := by
  let : Algebra B A := d.s.toAlgebra
  have : Module.Finite B A := RingHom.finite_algebraMap.mp d.source_finite
  have : Algebra.Etale B A := RingHom.etale_algebraMap.mp d.source_etale
  have := Module.FinitePresentation.of_finite_of_finitePresentation B A
  have := Algebra.Smooth.flat B A
  have : Module.Projective B A := Module.Flat.projective_of_finitePresentation
  exact d.integral_of_projective rfl

/-- Any base of finite type whose functions are respected by arrows suffices.
This avoids assuming finite type over the unknown invariant algebra. -/
theorem finite_inclusion (k : Type*) [CommRing k] [Algebra k B] [Algebra.FiniteType k B]
    (hk : d.s.comp (algebraMap k B) = d.t.comp (algebraMap k B)) :
    Module.Finite d.invariants B := by
  let r : k →+* d.invariants := (algebraMap k B).codRestrict d.invariants
    (fun x => DFunLike.congr_fun hk x)
  let : Algebra k d.invariants := r.toAlgebra
  have : IsScalarTower k d.invariants B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k d.invariants B
  have := d.integral_inclusion
  exact Algebra.IsIntegral.finite

theorem finite_map (k : Type*) [CommRing k] [Algebra k B] [Algebra.FiniteType k B]
    (hk : d.s.comp (algebraMap k B) = d.t.comp (algebraMap k B)) : IsFinite d.quotientMap := by
  have : IsFinite (Sp.map (algebraMap d.invariants B)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (d.finite_inclusion k hk))
  unfold quotientMap
  infer_instance

/-- Geometric surjectivity already holds without any finite type assumption. -/
theorem lift_geometric {K : Type u} [Field K] [IsAlgClosed K] (z : Sp K ⟶ Sp d.invariants) :
    ∃ x : Sp K ⟶ D.U, x ≫ d.quotientMap = z := by
  let f := algebraMap d.invariants B
  have hi : f.IsIntegral := d.integral_inclusion.1
  have hk : RingHom.ker f ≤ RingHom.ker (Sp.pre z) := by
    intro a ha
    have h0 : a = 0 := Subtype.ext (RingHom.mem_ker.mp ha)
    exact h0.symm ▸ Ideal.zero_mem _
  obtain ⟨x, hx⟩ := lift_algClosed_of_integral hi (Sp.pre z) hk
  refine ⟨Sp.map x ≫ d.obj.hom, ?_⟩
  change (Sp.map x ≫ d.obj.hom) ≫ d.obj.inv ≫ Sp.map f = z
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Sp.map_comp, hx, Sp.map_pre]

omit [GroupoidLaws D] [IsFinite D.s] in
/-- The affine equalizer represents descent to every affine target. -/
theorem desc_affine {T : Type u} [CommRing T] (g : D.U ⟶ Sp T) (hg : D.s ≫ g = D.t ≫ g) :
    ∃! f : Sp d.invariants ⟶ Sp T, d.quotientMap ≫ f = g := by
  let r := Sp.pre (d.obj.hom ≫ g)
  have e : d.s.comp r = d.t.comp r := by
    apply map_inj
    rw [Sp.map_comp, Sp.map_comp, show Sp.map r = _ from Sp.map_pre _,
      map_s_assoc, map_t_assoc, hg]
  let w := r.codRestrict d.invariants (fun x => DFunLike.congr_fun e x)
  have hw : (algebraMap d.invariants B).comp w = r := rfl
  refine ⟨Sp.map w, ?_, ?_⟩
  · change d.quotientMap ≫ Sp.map w = g
    rw [quotientMap, Category.assoc, ← Sp.map_comp, hw, Sp.map_pre, Iso.inv_hom_id_assoc]
  · intro f hf
    rw [← Sp.map_pre f] at hf ⊢
    apply congrArg Sp.map
    have h : (algebraMap d.invariants B).comp (Sp.pre f) = r := by
      apply map_inj
      rw [Sp.map_comp, Sp.map_pre (d.obj.hom ≫ g), ← hf, quotientMap,
        Category.assoc, Iso.hom_inv_id_assoc]
    exact RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun h x)

/-- Surjectivity on the whole prime spectrum, without a finite type condition. -/
theorem surjective : Surjective d.quotientMap := by
  have h : (algebraMap d.invariants B).IsIntegral := d.integral_inclusion.1
  have : Surjective (Sp.map (algebraMap d.invariants B)) :=
    ⟨h.comap_surjective (fun _ _ e => Subtype.ext e)⟩
  unfold quotientMap
  infer_instance

/-- If the base is affine, finite type over it supplies both hypotheses of `finite_map`. -/
theorem finite_over_base [IsAffine S] [LocallyOfFiniteType D.p] : IsFinite d.quotientMap := by
  let g := d.obj.hom ≫ D.p ≫ S.isoSpec.hom
  let r := Sp.pre (A := Γ(S, ⊤)) (B := B) g
  have hr : r.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom r)).mp
    change LocallyOfFiniteType (Sp.map r)
    rw [Sp.map_pre]
    unfold g
    infer_instance
  let : Algebra Γ(S, ⊤) B := r.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) B := RingHom.finiteType_algebraMap.mp hr
  apply d.finite_map Γ(S, ⊤)
  change d.s.comp r = d.t.comp r
  apply map_inj
  rw [Sp.map_comp, Sp.map_comp, Sp.map_pre]
  unfold g
  rw [map_s_assoc, map_t_assoc, ← Category.assoc D.s, D.over, Category.assoc]

end Chart

/-- A finite source over an affine object gives affine arrow coordinates automatically. -/
def canonical (D : Atlas S) [IsAffine D.U] [IsFinite D.s] : Chart D Γ(D.U, ⊤) Γ(D.R, ⊤) := by
  have : IsAffine D.R := isAffine_of_isAffineHom D.s
  exact ⟨D.U.isoSpec.symm, D.R.isoSpec.symm⟩

/-- Affine quotient over a base of finite type, without hypotheses on the arrow
coordinates or the equalizer ring. -/
theorem affine_quotient (D : Atlas S) [GroupoidLaws D] [IsFinite D.s] [IsAffine D.U]
    [IsAffine S] [LocallyOfFiniteType D.p] :
    ∃ (Q : Scheme.{u}) (_ : IsAffine Q) (q : D.U ⟶ Q),
      D.s ≫ q = D.t ≫ q ∧ IsFinite q ∧ Surjective q ∧
      ∀ {T : Type u} [CommRing T] (g : D.U ⟶ Sp T), D.s ≫ g = D.t ≫ g →
        ∃! f : Q ⟶ Sp T, q ≫ f = g := by
  let d := canonical D
  exact ⟨Sp d.invariants, inferInstance, d.quotientMap, d.quotient_eq,
    d.finite_over_base, d.surjective, fun g hg => d.desc_affine g hg⟩
end Atlas

#print axioms Chart.translation
#print axioms Chart.charpoly_invariant
#print axioms Chart.integral_inclusion
#print axioms Chart.lift_geometric
#print axioms affine_quotient

end Positive.Active.GroupoidInvariant
end
