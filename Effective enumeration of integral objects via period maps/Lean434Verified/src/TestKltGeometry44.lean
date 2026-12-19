import PMKlt42
import Mathlib.NumberTheory.BernoulliPolynomials
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-!
# §6.1. Equivariant projective coordinates on a collided Stein fibre

The fibre is the one over the point of the relative normalization, not the
whole inverse image of the original point. We use the Segre product of all
translates of a relative embedding. Coordinates are products of representatives
chosen once on the fibre, so rotation has no point-dependent scalar.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000

namespace Positive.TheoremSix.KltDescent
open KltFixed.Cone

section Orbit
variable {A T : Scheme.{0}} {ι κ : Type} [Finite ι] [Finite κ]

private theorem relative_segre (u : A ⟶ T) [IsProper u] (f : A ⟶ PSpace ι)
    [IsClosedImmersion (prod.lift u f)] (g : A ⟶ PSpace κ) :
    IsClosedImmersion (prod.lift u (prod.lift f g ≫ PSpace.segre ι κ)) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rw [← IsProper.comp_iff (g := prod.fst), prod.lift_fst]
    infer_instance
  constructor
  intro B a b eq
  have eu : a ≫ u = b ≫ u := by simpa using congrArg (· ≫ prod.fst) eq
  have ef : a ≫ prod.lift f g = b ≫ prod.lift f g := by
    rw [← cancel_mono (PSpace.segre ι κ)]
    simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) eq
  apply (cancel_mono (prod.lift u f)).mp
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst] using eu
  · simpa only [Category.assoc, prod.lift_snd, prod.lift_fst] using congrArg (· ≫ prod.fst) ef

omit [Finite ι] [Finite κ] in
private theorem segre_rep (a : A.pt ℂ) (f : A ⟶ PSpace ι) (g : A ⟶ PSpace κ)
    {v : ι → ℂ} {w : κ → ℂ} (hv : PSpace.Rep (f.pt a) v) (hw : PSpace.Rep (g.pt a) w) :
    PSpace.Rep ((prod.lift f g ≫ PSpace.segre ι κ).pt a) (fun ij ↦ v ij.1 * w ij.2) := by
  apply PSpace.rep_iff_hasCoords.mpr
  rw [Scheme.pt.hom_pt, ← Category.assoc, prod.comp_lift]
  simp only [map_mul]
  exact hv.hasCoords.segre hw.hasCoords

/-- In a word of length `n+1`, detach its final letter. This form of the recursion
also works when some of the corresponding homogeneous coordinates are zero. -/
private theorem orbit_embedding (u : A ⟶ T) [IsProper u] (f : A ⟶ PSpace ι)
    [IsClosedImmersion (prod.lift u f)] (d : End A) {S : Type} (z : S → A.pt ℂ)
    (D : S → S) (act : ∀ s, d.pt (z s) = z (D s)) (w : S → ι → ℂ)
    (hw : ∀ s, PSpace.Rep (f.pt (z s)) (w s)) (n : ℕ) :
    ∃ (J : Type) (_ : Finite J) (k : A ⟶ PSpace J) (v : S → J → ℂ),
      IsClosedImmersion (prod.lift u k) ∧ (∀ s, PSpace.Rep (k.pt (z s)) (v s)) ∧
      ∀ i, ∃ (a : ι) (b : S → ℂ),
        (∀ s, v (D s) i = b s * w (D^[n+1] s) a) ∧ ∀ c, ∃ j, ∀ s, v s j = w s c * b s := by
  induction n with
  | zero =>
    refine ⟨ι, inferInstance, f, w, inferInstance, hw, fun i ↦
      ⟨i, fun _ ↦ 1, fun s ↦ ?_, fun c ↦ ⟨c, fun s ↦ ?_⟩⟩⟩ <;> simp
  | succ n ih =>
    obtain ⟨J, fin, k, v, cl, rep, last⟩ := ih
    let g := d ≫ k
    refine ⟨ι × J, inferInstance, prod.lift f g ≫ PSpace.segre ι J,
      fun s ij ↦ w s ij.1 * v (D s) ij.2, relative_segre u f g, ?_, ?_⟩
    · intro s
      apply segre_rep _ _ _ (hw s)
      rw [show g = d ≫ k from rfl, Scheme.pt.pt_comp, act]
      exact rep _
    · rintro ⟨i,j⟩
      obtain ⟨a,b,hb,hj⟩ := last j
      obtain ⟨j',eq⟩ := hj i
      refine ⟨a, fun s ↦ w (D s) i * b (D s), fun s ↦ ?_, fun c ↦ ⟨(c,j'), fun s ↦ ?_⟩⟩
      · dsimp only
        rw [hb, Function.iterate_succ_apply D (n+1), mul_assoc]
      · dsimp only
        rw [eq]

end Orbit

section ClosedCone
open MvPolynomial
variable {A T : Scheme.{0}} {J : Type} [Finite J]

private theorem fibre_closed (u : A ⟶ T) [IsProper u] (t : T.pt ℂ) (k : A ⟶ PSpace J)
    [IsClosedImmersion (prod.lift u k)] :
    IsClosedImmersion (prod.lift (pullback.snd u t.hom) (pullback.fst u t.hom ≫ k)) := by
  let i := pullback.fst u t.hom
  let π := pullback.snd u t.hom
  change IsClosedImmersion (prod.lift π (i ≫ k))
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rw [← IsProper.comp_iff (g := prod.fst), prod.lift_fst]
    exact inferInstanceAs (IsProper (pullback.snd u t.hom))
  constructor
  intro B a b eq
  have eπ : a ≫ π = b ≫ π := by simpa using congrArg (· ≫ prod.fst) eq
  have ek : a ≫ i ≫ k = b ≫ i ≫ k := by simpa using congrArg (· ≫ prod.snd) eq
  apply pullback.hom_ext _ eπ
  apply (cancel_mono (prod.lift u k)).mp
  apply prod.hom_ext
  · change (a ≫ i) ≫ _ ≫ _ = (b ≫ i) ≫ _ ≫ _
    rw [prod.lift_fst, Category.assoc, Category.assoc, show i ≫ u = π ≫ t.hom from
      pullback.condition, ← Category.assoc, eπ, Category.assoc]
  · simpa only [Category.assoc, prod.lift_snd] using ek

omit [Finite J] in
private theorem fibre_points (u : A ⟶ T) (t : T.pt ℂ) (k : A ⟶ PSpace J) (y : (PSpace J).pt ℂ) :
    (∃ a : A.pt ℂ, u.pt a = t ∧ k.pt a = y) ↔
      ∃ b : (pullback u t.hom).pt ℂ, (pullback.snd u t.hom).pt b = Sp.pt (RingHom.id ℂ) ∧
        (pullback.fst u t.hom ≫ k).pt b = y := by
  let i := pullback.fst u t.hom
  let π := pullback.snd u t.hom
  change _ ↔ ∃ b, π.pt b = _ ∧ (i ≫ k).pt b = y
  constructor
  · rintro ⟨z,ht,hz⟩
    let b : (pullback u t.hom).pt ℂ := ⟨pullback.lift z.hom (𝟙 _) (by
      rw [Category.id_comp]; exact congrArg Scheme.pt.hom ht)⟩
    have hi : i.pt b = z := Scheme.pt.ext (pullback.lift_fst ..)
    refine ⟨b, Scheme.pt.ext ?_, by rw [Scheme.pt.pt_comp, hi, hz]⟩
    rw [Scheme.pt.hom_pt, Sp.hom_pt]
    simpa using (show b.hom ≫ π = 𝟙 _ from pullback.lift_snd ..)
  · rintro ⟨b,hπ,hk⟩
    refine ⟨i.pt b, Scheme.pt.ext ?_, by rw [← Scheme.pt.pt_comp, hk]⟩
    have eq := congrArg Scheme.pt.hom hπ
    rw [Scheme.pt.hom_pt, Sp.hom_pt] at eq
    rw [Scheme.pt.hom_pt, Scheme.pt.hom_pt, Category.assoc,
      show i ≫ u = π ≫ t.hom from pullback.condition, ← Category.assoc, eq]
    simp

/-- Equations on the actual fibre. We only need their set of complex solutions,
so there is no reducedness or flatness condition on the scheme fibre. -/
private theorem fibre_equations (u : A ⟶ T) [IsProper u] (t : T.pt ℂ) (k : A ⟶ PSpace J)
    [IsClosedImmersion (prod.lift u k)] :
    ∃ E : Set (MvPolynomial J ℂ), ∀ (y : (PSpace J).pt ℂ) (v : J → ℂ), PSpace.Rep y v →
      ((∃ a : A.pt ℂ, u.pt a = t ∧ k.pt a = y) ↔ ∀ q ∈ E, aeval v q = 0) := by
  let i := pullback.fst u t.hom
  let π := pullback.snd u t.hom
  have emb := fibre_closed u t k
  refine ⟨PSpace.polys (prod.lift π (i ≫ k)), fun y v hv ↦ ?_⟩
  have test := hv.exists_lift_iff π (i ≫ k) (Sp.pt (RingHom.id ℂ))
  rw [Sp.toRingHom_pt] at test
  simp only [aeval_eq_eval]
  exact (fibre_points u t k y).trans test

end ClosedCone

section Coordinates
open MvPolynomial
variable {S J : Type}

/-- Linear forms of the given projective embedding, evaluated on its affine cone. -/
def coneSeries (v : S → J → ℂ) : Submodule ℂ (S × ℂ → ℂ) :=
  Submodule.span ℂ (range (fun i ↦ fun y : S × ℂ ↦ y.2 * v y.1 i))

private def letter (v : S → J → ℂ) (i : J) : coneSeries v :=
  ⟨fun y ↦ y.2 * v y.1 i, Submodule.subset_span ⟨i, rfl⟩⟩

private theorem realize_letters (v : S → J → ℂ) (ρ : coneSeries v → ℂ)
    (h : ∀ H : MvPolynomial (coneSeries v) ℂ,
      (∀ y : S × ℂ, aeval (fun u : coneSeries v ↦ u.val y) H = 0) → aeval ρ H = 0)
    (y : S × ℂ) (e : ∀ i, ρ (letter v i) = y.2 * v y.1 i) :
    ∀ u : coneSeries v, ρ u = u.val y := by
  rintro ⟨f,hf⟩
  change ρ ⟨f,hf⟩ = f y
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨i,rfl⟩ := hg; exact e i
  | zero =>
    change ρ 0 = 0
    simpa using h (X 0) (by intro a; simp)
  | add f g hf hg ihf ihg =>
    let a : coneSeries v := ⟨f,hf⟩
    let b : coneSeries v := ⟨g,hg⟩
    have eq := h (X (a + b) - (X a + X b)) (by intro x; simp)
    change ρ (a + b) = f y + g y
    simp only [map_sub, map_add, aeval_X, sub_eq_zero] at eq
    exact eq.trans (congrArg₂ (· + ·) ihf ihg)
  | smul c f hf ih =>
    let a : coneSeries v := ⟨f,hf⟩
    have eq := h (X (c • a) - C c * X a) (by intro x; simp)
    change ρ (c • a) = c * f y
    simp only [map_sub, map_mul, aeval_C, aeval_X, sub_eq_zero] at eq
    exact eq.trans (congrArg (c * ·) ih)

private theorem cone_closed {A T : Scheme.{0}} [Finite J] (u : A ⟶ T) [IsProper u]
    (t : T.pt ℂ) (k : A ⟶ PSpace J) [IsClosedImmersion (prod.lift u k)]
    (v : {a : A.pt ℂ // u.pt a = t} → J → ℂ)
    (hv : ∀ s, PSpace.Rep (k.pt s.val) (v s)) (s₀ : {a : A.pt ℂ // u.pt a = t}) :
    ClosedImage (coneSeries v) := by
  intro ρ h
  let w := ρ ∘ letter v
  by_cases hz : ∀ i, w i = 0
  · refine ⟨(s₀,0), realize_letters v ρ h _ (fun i ↦ ?_)⟩
    exact (hz i).trans (zero_mul _).symm
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  obtain ⟨y,hy⟩ := (PSpace.unimod_of_isUnit (v := w) (i := i) (isUnit_iff_ne_zero.mpr hi)).exists_pt
  obtain ⟨E,test⟩ := fibre_equations u t k
  have all : ∀ q ∈ E, aeval w q = 0 := by
    intro q hq
    -- Multiplication by one nonzero coordinate deals with the vertex without
    -- any hypothesis about degrees in the chosen set of equations.
    have van := h (rename (letter v) (X i * q)) (by
      rintro ⟨s,c⟩
      rw [aeval_rename, map_mul, aeval_X]
      by_cases hc : c = 0
      · exact mul_eq_zero_of_left (show c * v s i = 0 by rw [hc, zero_mul]) _
      let b : ℂˣ := Units.mk0 c hc
      exact mul_eq_zero_of_right _ ((test _ _ ((hv s).unit_smul b)).mp
        ⟨s.val,s.property,rfl⟩ q hq))
    rw [aeval_rename, map_mul, aeval_X] at van
    exact (mul_eq_zero.mp van).resolve_left hi
  obtain ⟨a,ha,eq⟩ := (test y w hy).mpr all
  let s : {a : A.pt ℂ // u.pt a = t} := ⟨a,ha⟩
  obtain ⟨b,hb⟩ := ((hv s).eq_iff hy).mp eq
  refine ⟨(s,b.val), realize_letters v ρ h _ (fun j ↦ ?_)⟩
  exact (congrFun hb j).symm

end Coordinates

section Embedding
variable {S J : Type} {A T : Scheme.{0}}

private theorem cone_linear (v : S → J → ℂ) :
    ∀ f ∈ coneSeries v, ∀ s c, f (s,c) = c * f (s,1) := by
  intro f hf s c
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨i,rfl⟩ := hg; simp
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply, ihf, ihg, mul_add]
  | smul a g _ ih => simp only [Pi.smul_apply, smul_eq_mul, ih, mul_left_comm a c]

private theorem cone_stable (v : S → J → ℂ) (D : S → S)
    (shift : ∀ i, ∃ j, ∀ s, v (D s) i = v s j) :
    ∀ f ∈ coneSeries v, f ∘ (fun y ↦ (D y.1,y.2)) ∈ coneSeries v := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    obtain ⟨j,hj⟩ := shift i
    exact Submodule.subset_span ⟨j,funext fun y ↦ congrArg (y.2 * ·) (hj y.1).symm⟩
  | zero => exact (coneSeries v).zero_mem
  | add f g _ _ ihf ihg => exact (coneSeries v).add_mem ihf ihg
  | smul a g _ ih => exact (coneSeries v).smul_mem a ih

private theorem cone_separates (u : A ⟶ T) (t : T.pt ℂ) (k : A ⟶ PSpace J)
    [IsClosedImmersion (prod.lift u k)] (v : {a : A.pt ℂ // u.pt a = t} → J → ℂ)
    (rep : ∀ s, PSpace.Rep (k.pt s.val) (v s)) :
    ∀ s r : {a : A.pt ℂ // u.pt a = t}, ∀ c : ℂ, c ≠ 0 →
      (∀ f ∈ coneSeries v, f (r,1) = c * f (s,1)) → r = s := by
  intro s r c hc he
  have eq : k.pt s.val = k.pt r.val := by
    refine ((rep s).eq_iff (rep r)).mpr ⟨Units.mk0 c hc, funext fun j ↦ ?_⟩
    have h : 1 * v r j = c * (1 * v s j) := he _ (letter v j).property
    rw [one_mul, one_mul] at h
    exact h.symm
  apply Subtype.ext
  apply Scheme.pt.ext
  apply (cancel_mono (prod.lift u k)).mp
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prod.lift_fst]
    exact congrArg Scheme.pt.hom (r.property.trans s.property.symm)
  · rw [Category.assoc, Category.assoc, prod.lift_snd]
    exact congrArg Scheme.pt.hom eq.symm

private theorem fibre_period (u : A ⟶ T) (t : T.pt ℂ) (d : End A)
    (pres : ∀ z : A.pt ℂ, u.pt z = t → u.pt (d.pt z) = t) (m : ℕ) (pow : d ^ m = 1) :
    ∀ s, (onFibre u t d pres)^[m] s = s := by
  let D := onFibre u t d pres
  intro s
  have iter (n : ℕ) : (D^[n] s).val = (d ^ n).pt s.val := by
    induction n with
    | zero => exact Scheme.pt.ext (Category.comp_id _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', End.mul_def, Scheme.pt.pt_comp, ← ih]
      rfl
  apply Subtype.ext
  rw [iter, pow]
  exact Scheme.pt.ext (Category.comp_id _)

/-- Construct the relative embedding itself, not just an action on an abstract
coordinate algebra. The deck operator need only preserve this one set of points. -/
theorem equivariant_fibre_embedding (u : A ⟶ T) [IsProjective u] (t : T.pt ℂ)
    (d : End A) (pres : ∀ z : A.pt ℂ, u.pt z = t → u.pt (d.pt z) = t)
    (m : ℕ) (pos : 0 < m) (pow : d ^ m = 1) :
    let S := {a : A.pt ℂ // u.pt a = t}
    let D := onFibre u t d pres
    ∃ (J : Type) (_ : Finite J) (k : A ⟶ PSpace J) (v : S → J → ℂ),
      IsClosedImmersion (prod.lift u k) ∧ (∀ s, PSpace.Rep (k.pt s.val) (v s)) ∧
      ∀ i, ∃ j, ∀ s, v (D s) i = v s j := by
  have := IsProjective.isProper u
  intro S D
  have cycle := fibre_period u t d pres m pow
  obtain ⟨ι, fin, f, hf⟩ := IsProjective.embedding (f := u)
  choose w hw using fun s : S ↦ PSpace.exists_rep (f.pt s.val)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨J, hJ, k, v, hk, hv, rot⟩ :=
    orbit_embedding u f d (fun s : S ↦ s.val) D (fun _ ↦ rfl) w hw n
  refine ⟨J, hJ, k, v, hk, hv, fun i ↦ ?_⟩
  obtain ⟨a,b,hb,hj⟩ := rot i
  obtain ⟨j,he⟩ := hj a
  exact ⟨j, fun s ↦ by rw [hb, he, cycle, mul_comm]⟩

end Embedding

section Hilbert
open private coords stable stable_cut stable_colon size vertex cut_size dim_piece
  split mult internal span_eigen from SixKltFixed

open Polynomial in
private theorem discrete_primitive (P : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ, ∀ t : ℚ, Q.eval (1+t) = Q.eval t + P.eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P + Q, fun t ↦ by rw [eval_add, hP, hQ, eval_add, eval_add]; ring⟩
  | monomial n b =>
    refine ⟨C (b / (n+1 : ℚ)) * Polynomial.bernoulli (n+1), fun t ↦ ?_⟩
    rw [eval_mul, eval_mul, eval_C, eval_C, bernoulli_eval_one_add, eval_monomial,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have ne : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

variable {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] [Algebra ℂ R]
    (G : ℕ × ZMod l → Submodule ℂ R) [GradedAlgebra G]

private def quotientHilbert (I : Ideal R) (n : ℕ) : ℚ :=
  ∑ a : ZMod l, (size I (G (n,a)) : ℚ)

/-- Keep the annihilator in the hyperplane sequence. Summing over characters
removes the shift in character; it does not require the hyperplane to be regular. -/
private theorem cut_hilbert (fd : ∀ i, FiniteDimensional ℂ (G i))
    {I : Ideal R} (hi : stable G I) {a : ZMod l} {x : R} (hx : x ∈ G (1,a)) (n : ℕ) :
    quotientHilbert G I (n+1) = quotientHilbert G (I ⊔ Ideal.span {x}) (n+1) +
      quotientHilbert G (I.colon {x}) n := by
  have rot (J : Ideal R) : quotientHilbert G J (n+1) =
      ∑ b : ZMod l, (size J (G ((1,a) + (n,b))) : ℚ) := by
    symm
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b ↦ by
      simp only [Prod.mk_add_mk, Nat.add_comm 1 n, Equiv.coe_addLeft]
  rw [rot, rot, quotientHilbert, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [cut_size G fd hi hx, Nat.cast_add]

/-- Existence, not a supplied Hilbert polynomial. If the colon ideal grows,
both terms come from strict enlargements. Otherwise we integrate the polynomial
of the hyperplane section and fix the integration constant at its first valid degree. -/
private theorem hilbert_quotient [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ (coords G) = ⊤) (fd : ∀ i, FiniteDimensional ℂ (G i))
    (I : Ideal R) (hi : stable G I) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, P.eval (n : ℚ) = quotientHilbert G I n := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases all : coords G ⊆ I
    · refine ⟨0, 1, fun n hn ↦ ?_⟩
      rw [Polynomial.eval_zero]
      exact (Finset.sum_eq_zero fun a _ ↦ by
        rw [size, inf_eq_left.mpr (vertex G gen hi all hn a), tsub_self, Nat.cast_zero]).symm
    obtain ⟨x,⟨a,hx⟩,out⟩ := Set.not_subset.mp all
    have gt : I < I ⊔ Ideal.span {x} := lt_of_le_not_ge le_sup_left
      (fun h ↦ out (h ((le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x})
        (Ideal.subset_span (Set.mem_singleton x)))))
    obtain ⟨P,N,hP⟩ := ih _ gt (stable_cut G hi hx)
    have seq := cut_hilbert G fd hi hx
    by_cases eq : I.colon {x} = I
    · rw [eq] at seq
      obtain ⟨Q,hQ⟩ := discrete_primitive P
      let c := quotientHilbert G I N - Q.eval (1 + (N : ℚ))
      refine ⟨Q.comp (1 + Polynomial.X) + Polynomial.C c, N, fun n hn ↦ ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_X]
      induction n, hn using Nat.le_induction with
      | base => dsimp [c]; ring
      | succ n hn prev =>
        rw [seq n, ← hP (n+1) (Nat.le.step hn), ← prev, hQ ((n+1 : ℕ) : ℚ),
          Nat.cast_add_one, add_comm (n : ℚ) 1]
        ring
    have lt : I < I.colon {x} := lt_of_le_of_ne (fun r hr ↦
      Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ hr)) (fun h ↦ eq h.symm)
    obtain ⟨T,M,hT⟩ := ih _ lt (stable_colon G hi hx)
    refine ⟨P + T.comp (Polynomial.X - 1), max N M + 1, ?_⟩
    rintro (_|n) hn
    · omega
    rw [seq n, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, hP (n+1) (by omega), Nat.cast_add_one,
      add_sub_cancel_right, hT n (by omega)]

private theorem hilbert_pieces [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ (coords G) = ⊤) (fd : ∀ i, FiniteDimensional ℂ (G i)) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, P.eval (n : ℚ) = (finrank ℂ (piece G n) : ℚ) := by
  have stable0 : stable G ⊥ := by
    intro r hr i
    rw [Ideal.mem_bot] at hr
    rw [hr,map_zero]; exact zero_mem _
  have bot : (⊥ : Ideal R).restrictScalars ℂ = ⊥ := by ext; rfl
  obtain ⟨P,N,hP⟩ := hilbert_quotient G gen fd ⊥ stable0
  refine ⟨P,N,fun n hn ↦ ?_⟩
  rw [hP n hn,dim_piece G fd, Nat.cast_sum]
  unfold quotientHilbert
  exact Finset.sum_congr rfl fun a _ ↦ by rw [size,bot,inf_bot_eq,finrank_bot,tsub_zero]

private theorem hilbert_coordinates [Algebra.FiniteType ℂ R]
    (A : ℕ → Submodule ℂ R) [GradedAlgebra A] (σ : R →ₐ[ℂ] R)
    (gen : Algebra.adjoin ℂ (A 1 : Set R) = ⊤) (fd : ∀ n, FiniteDimensional ℂ (A n))
    (pres : ∀ n, ∀ x ∈ A n, σ x ∈ A n) (per : ∀ x, σ^[l] x = x) :
    ∃ (P : Polynomial ℚ) (N : ℕ), ∀ n ≥ N, P.eval (n : ℚ) = (finrank ℂ (A n) : ℚ) := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑l)
  have hz : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l (Fact.out : l.Prime).ne_zero
  let B := split (p := l) A σ ζ
  have : SetLike.GradedMonoid B := mult A σ hz
  let _ : GradedAlgebra B := (internal A σ hz pres per).gradedAlgebra
  have span (n) : piece B n = A n := span_eigen A σ hz pres per n
  have genB : Algebra.adjoin ℂ (coords B) = ⊤ := by
    let C := Algebra.adjoin ℂ (coords B)
    have le : A 1 ≤ C.toSubmodule := by
      rw [← span 1]
      exact iSup_le fun a x hx ↦ Algebra.subset_adjoin ⟨a,hx⟩
    exact top_unique (gen ▸ (show Algebra.adjoin ℂ (A 1 : Set R) ≤ C from
      Algebra.adjoin_le fun _ hx ↦ le hx))
  have fdB (i) : FiniteDimensional ℂ (B i) := by
    have := fd i.1
    exact Submodule.finiteDimensional_of_le (show B i ≤ A i.1 from inf_le_left)
  obtain ⟨P,N,hP⟩ := hilbert_pieces B genB fdB
  exact ⟨P,N,fun n hn ↦ by rw [← span, hP n hn]⟩

end Hilbert

section Collision
open private ringOf forms map_forms generated pull pull_preserves graded_forms coord realize extrapolate
  from SixKltFixed
open KltTransport
open private preserve from SixKltTransport

/-- Divisibility on the actual affine cone, without `OneTest`. A point of the
coordinate algebra on an eigenline evaluates at a point of the scheme fibre;
separation then contradicts the freeness of the deck operator. -/
private theorem cone_dvd {A T : Scheme.{0}} (u : A ⟶ T) [IsProper u] (a : A.pt ℂ)
    (d : End A) (pres : ∀ z : A.pt ℂ, u.pt z = u.pt a → u.pt (d.pt z) = u.pt a)
    (free : ∀ z : A.pt ℂ, d.pt z ≠ z) (l : ℕ) [Fact l.Prime] (pow : d ^ l = 1)
    {J : Type} [Finite J] (k : A ⟶ PSpace J) [IsClosedImmersion (prod.lift u k)]
    (v : {z : A.pt ℂ // u.pt z = u.pt a} → J → ℂ)
    (rep : ∀ s, PSpace.Rep (k.pt s.val) (v s))
    (rot : ∀ i, ∃ j, ∀ s, v (onFibre u (u.pt a) d pres s) i = v s j) :
    ∃ (H : Polynomial ℚ) (N : ℕ) (z : ℤ), H.eval 0 = l * (z : ℚ) ∧
      ∀ n ≥ N, H.eval (n : ℚ) = (finrank ℂ ↥(coneSeries v ^ n) : ℚ) ∧
        l ∣ finrank ℂ ↥(coneSeries v ^ n) := by
  let S := {z : A.pt ℂ // u.pt z = u.pt a}
  let D := onFibre u (u.pt a) d pres
  let L := coneSeries v
  let τ : S × ℂ → S × ℂ := fun y ↦ (D y.1, y.2)
  have stable : ∀ f ∈ L, f ∘ τ ∈ L := cone_stable v D rot
  have cl := cone_closed u (u.pt a) k v rep ⟨a,rfl⟩
  have fg : L.FG := Submodule.fg_span (Set.finite_range _)
  have ft : Algebra.FiniteType ℂ (ringOf L) := by
    refine ⟨(ringOf L).fg_top.mpr ?_⟩
    obtain ⟨s,hs⟩ := fg
    change (Algebra.adjoin ℂ (L : Set (S × ℂ → ℂ))).FG
    rw [← hs,Algebra.adjoin_span]
    exact Subalgebra.fg_adjoin_finset _
  let r : S × ℂ → S × ℂ := fun y ↦ (y.1,2*y.2)
  have hr (f) (hf : f ∈ L) : f ∘ r = (2 : ℂ) • f := by
    funext ⟨s,z⟩
    change f (s,2*z) = 2 * f (s,z)
    rw [cone_linear v f hf,cone_linear v f hf s z,mul_assoc]
  let _ : GradedAlgebra (forms L) := (graded_forms L r hr).gradedAlgebra
  have fd (n : ℕ) : FiniteDimensional ℂ (forms L n) := by
    apply Module.Finite.iff_fg.mpr
    apply Submodule.fg_of_fg_map_injective (ringOf L).val.toLinearMap Subtype.val_injective
    rw [map_forms]; exact fg.pow n
  have dim (n : ℕ) : finrank ℂ (forms L n) = finrank ℂ (L ^ n : Submodule ℂ (S × ℂ → ℂ)) := by
    rw [← map_forms]
    exact (Submodule.finrank_map_subtype_eq (ringOf L).toSubmodule (forms L n)).symm
  have cycle (x : ringOf L) : (pull L τ stable)^[l] x = x := by
    apply Subtype.ext
    funext ⟨s,z⟩
    have iter (n : ℕ) (b : S) : ((pull L τ stable)^[n] x).val (b,z) = x.val (D^[n] b,z) := by
      induction n generalizing b with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply D]; exact ih (D b)
    rw [iter, show D^[l] s = s from fibre_period u (u.pt a) d pres l pow s]
  obtain ⟨H,M,hM⟩ := hilbert_coordinates (l := l) (forms L) (pull L τ stable)
    (generated L) fd (pull_preserves L τ stable) cycle
  have hilb (n : ℕ) (hn : M ≤ n) : H.eval (n : ℚ) = (finrank ℂ ↥(coneSeries v ^ n) : ℚ) := by
    rw [hM n hn,dim]
  have tail : ∃ N : ℕ, ∀ n ≥ N, l ∣ finrank ℂ ↥(coneSeries v ^ n) := by
    by_contra h
    obtain ⟨f,c,cp,⟨x,hx,nz⟩,eig⟩ := fixed_line (p := l) (forms L) (pull L τ stable)
      (generated L) fd (pull_preserves L τ stable) cycle (by
        rintro ⟨N,hN⟩
        exact h ⟨N,fun n hn ↦ by rw [← dim]; exact hN n hn⟩)
    obtain ⟨⟨s,z⟩,hy⟩ := realize L cl f
    rw [forms,pow_one] at hx eig
    have hz : z ≠ 0 := by
      intro he
      apply nz
      refine (hy ⟨x.val,hx⟩).trans ?_
      change x.val (s,z) = 0
      rw [cone_linear v x.val hx, he, zero_mul]
    have hc : c ≠ 0 := fun e ↦ zero_ne_one ((zero_pow (Fact.out : l.Prime).ne_zero).symm.trans
      (e ▸ cp))
    apply free s.val
    suffices D s = s from congrArg Subtype.val this
    refine cone_separates u (u.pt a) k v rep s (D s) c hc ?_
    intro w hw
    have eq : w (D s,z) = c * w (s,z) := (hy ⟨w ∘ τ,stable w hw⟩).symm.trans
      ((eig (coord L ⟨w,hw⟩) hw).trans (congrArg (c * ·) (hy ⟨w,hw⟩)))
    rw [cone_linear v w hw,cone_linear v w hw s z,mul_left_comm c] at eq
    exact mul_left_cancel₀ hz eq
  obtain ⟨N,hN⟩ := tail
  obtain ⟨z,hz⟩ := extrapolate l (H.natDegree+1) (fun x ↦ H.eval x)
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)) (max N M) (by
      intro n hn
      obtain ⟨q,hq⟩ := hN n (by omega)
      exact ⟨q,by rw [hilb n (by omega),hq]; push_cast; rfl⟩) 0
  rw [Nat.cast_zero] at hz
  exact ⟨H,max N M,z,hz,fun n hn ↦ ⟨hilb n (by omega),hN n (by omega)⟩⟩

variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- A collision on a connected finite étale detector forces an actual projective
embedding of the Stein fibre. The Hilbert polynomial of the reduced image exists;
its value at zero and the entire tail of the Hilbert function are divisible by `l`.
No linearization, Hilbert polynomial or vanishing theorem is supplied as input. -/
theorem collision_hilbert_polynomial (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] [ConnectedSpace A] (d : End A) (de : d ≫ e = e)
    (l : ℕ) (hl : l.Prime) (ord : orderOf d = l) (a : A.pt ℂ) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    u.pt (d.pt a) = u.pt a →
      ∃ (J : Type) (_ : Finite J) (k : A ⟶ PSpace J)
        (v : {z : A.pt ℂ // u.pt z = u.pt a} → J → ℂ),
        IsClosedImmersion (prod.lift u k) ∧ (∀ s, PSpace.Rep (k.pt s.val) (v s)) ∧
        ∃ (H : Polynomial ℚ) (N : ℕ) (z : ℤ), H.eval 0 = l * (z : ℚ) ∧
          ∀ n ≥ N, H.eval (n : ℚ) = (finrank ℂ ↥(coneSeries v ^ n) : ℚ) ∧
            l ∣ finrank ℂ ↥(coneSeries v ^ n) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u hit
  obtain ⟨_,_,_,hu,_⟩ := detector_modification hp e
  have pres := preserve (e ≫ p) d (by rw [← Category.assoc,de]) a (u.pt a) rfl hit
  have pow : d ^ l = 1 := ord ▸ pow_orderOf_eq_one d
  have free (z : A.pt ℂ) : d.pt z ≠ z := by
    intro eq
    have one := KltLocalFixed.deck_eq_one_of_fixed e d de z eq
    rw [one,orderOf_one] at ord
    exact hl.ne_one ord.symm
  obtain ⟨J,fin,k,v,cl,rep,rot⟩ := equivariant_fibre_embedding u (u.pt a) d pres l hl.pos pow
  have := IsProjective.isProper u
  have : Fact l.Prime := ⟨hl⟩
  exact ⟨J,fin,k,v,cl,rep,cone_dvd u a d pres free l pow k v rep rot⟩

end Collision

#print axioms equivariant_fibre_embedding
#print axioms collision_hilbert_polynomial

end Positive.TheoremSix.KltDescent
