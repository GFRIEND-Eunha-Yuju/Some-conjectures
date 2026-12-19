import ConeDiscrepancy

/-!
# Gluing the squared logarithmic residue of the quotient cone (§7)

Use the same ordered triple `s,a,b` on every scheme over the complex quotient.
Restriction of its volume includes the determinant of the cotangent comparison.
Restriction of the exceptional section includes the change of Cartier frame.
Both factors are kept in the equality comparing the two normalized squares.
-/

noncomputable section

namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts.Glue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData ComplexFibre Q478.Branch
open scoped nonZeroDivisors

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

section Forms
variable {Z W : Scheme.{0}} (q : Z ⟶ Sp D)

/-- The scheme-theoretic inverse image of the vertex. -/
def exc : Z.IdealSheafData := (Sp.ideal center).comap (q ≫ base)

def branchDiv : Z.IdealSheafData :=
  (Sp.ideal (Ideal.span {discriminant})).comap (q ≫ base)

def disc : Z.Raw := (q ≫ base).spCoord discriminant

def ordered : Fin 3 → Z.Raw :=
  ![(q ≫ base).spCoord sCoord, (q ≫ base).spCoord aCoord, (q ≫ base).spCoord bCoord]

def vol (h : SmoothN (q ≫ πX) 3) : Z.Raw :=
  fun z => h.volume z (fun j => ordered q j z)

def logLine : Z.Line := canonical (q ≫ πX) * cartierLine (exc q)

def numerator (h : SmoothN (q ≫ πX) 3) : Z.Raw := (vol q h * cartierSection (exc q)) ^ 2

lemma exc_chart (i : Axis) : exc (contraction i) = E i := (E_eq i).symm

lemma cuts_disc : Cuts (branchDiv q) 1 (disc q) where
  reg z := Z.regAt_𝒪.mpr ((q ≫ base).regAt_spCoord _ _)
  stalk z := by
    rw [branchDiv, disc, stalk_comap, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
      Sp.raw_apply]

lemma reg_numerator (h : SmoothN (q ≫ πX) 3) (he : (exc q).IsCartier) :
    (logLine q ^ 2).Reg (numerator q h) := by
  have hr : (canonical (q ≫ πX)).Reg (vol q h) := by
    intro z
    exact h.cot.regAt_volume (t := fun j x => cotangent.dx _ x (ordered q j x))
      (fun j => cotangent.regAt_dx _ (by fin_cases j <;> exact (q ≫ base).regAt_spCoord _ _))
  exact (hr.mul (cuts_cartier he).reg).pow 2

/-- The change from `(s,b,a)` to `(s,a,b)` negates the determinant on the second chart. -/
lemma chart_square (i : Axis) (h : SmoothN (πY i) 3) :
    numerator (contraction i) h = (topForm i h * cartierSection (E i)) ^ 2 := by
  rw [numerator, exc_chart, mul_pow, mul_pow]
  congr 1
  funext y
  rw [Pi.pow_apply, Pi.pow_apply]
  cases i with
  | a => rfl
  | b =>
    have e : (fun j => parameters .b j y) =
        (fun j => ordered (contraction .b) j y) ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext j
      fin_cases j <;> rfl
    have s := (h.cot.volume y).map_swap
      (cotangent.dx (πY .b) y ∘ (fun j => ordered (contraction .b) j y))
      (i := 1) (j := 2) (by decide)
    have ev : topForm .b h y = - vol (contraction .b) h y := by
      unfold topForm
      rw [e]
      exact s
    rw [ev, neg_sq]

lemma chart_cuts (i : Axis) (h : SmoothN (πY i) 3) :
    Cuts (branchDiv (contraction i)) (logLine (contraction i) ^ 2)
      (numerator (contraction i) h) := by
  rw [chart_square, logLine, exc_chart]
  exact bicanonical_cuts i h

variable {q} {r : W ⟶ Sp D} (p : W ⟶ Z) (e : p ≫ q = r)
include e

lemma exc_pull : (exc q).comap p = exc r := by
  rw [exc, exc, ← comap_comp, ← Category.assoc, e]

lemma branch_pull : (branchDiv q).comap p = branchDiv r := by
  rw [branchDiv, branchDiv, ← comap_comp, ← Category.assoc, e]

lemma disc_pull : p.rawMap (disc q) = disc r := by
  rw [disc, disc, ← Scheme.Hom.comp_spCoord, ← Category.assoc, e]

lemma over_base : p ≫ q ≫ πX = r ≫ πX := by rw [← Category.assoc, e]

lemma vol_pull (h : SmoothN (q ≫ πX) 3) (k : SmoothN (r ≫ πX) 3) :
    vol r k = h.jacobian k (over_base p e) * p.rawMap (vol q h) := by
  have ho (j : Fin 3) : ordered r j = p.rawMap (ordered q j) := by
    have ha (a : QuotientRing) : (r ≫ base).spCoord a = p.rawMap ((q ≫ base).spCoord a) := by
      rw [← Scheme.Hom.comp_spCoord, ← Category.assoc, e]
    fin_cases j
    · exact ha sCoord
    · exact ha aCoord
    · exact ha bCoord
  funext x
  have ez : (fun j => ordered r j x) = (p.mapOs x) ∘ (fun j => ordered q j (p x)) :=
    funext fun j => by rw [ho, Scheme.Hom.rawMap_apply]; rfl
  unfold vol
  rw [ez]
  exact h.volume_pull k (over_base p e) x _

/-- `u` changes the Cartier frame from the pulled-back one to the chosen one on `W`. -/
lemma cartier_change (he : (exc q).IsCartier) (hr : (exc r).IsCartier) :
    ∃ u : W.Rawˣ, (cartierLine (exc r) / p.lineMap (cartierLine (exc q))).Reg u.val ∧
      p.rawMap (cartierSection (exc q)) * u.val = cartierSection (exc r) := by
  have hp := (cuts_cartier he).comap p
  rw [exc_pull p e] at hp
  exact hp.exists_iso (cuts_cartier hr) hr

lemma numerator_pull (h : SmoothN (q ≫ πX) 3) (k : SmoothN (r ≫ πX) 3)
    (u : W.Rawˣ) (hu : p.rawMap (cartierSection (exc q)) * u.val = cartierSection (exc r)) :
    p.rawMap (numerator q h) * (h.jacobian k (over_base p e) * u.val) ^ 2 = numerator r k := by
  rw [numerator, numerator, vol_pull p e h k, ← hu, map_pow, map_mul]
  ring

end Forms

section Descent
variable {Z W : Scheme.{0}} {q : Z ⟶ Sp D} {r : W ⟶ Sp D}

/-- Exact compatibility, with the Jacobian and Cartier unit made explicit. -/
lemma frame_pull (p : W ⟶ Z) (e : p ≫ q = r) (h : SmoothN (q ≫ πX) 3)
    (k : SmoothN (r ≫ πX) 3) (hd : (branchDiv r).IsCartier)
    {s : Z.Raw} {t : W.Raw} (hs : disc q * s = numerator q h)
    (ht : disc r * t = numerator r k) (u : W.Rawˣ)
    (hu : p.rawMap (cartierSection (exc q)) * u.val = cartierSection (exc r)) :
    p.rawMap s * (h.jacobian k (over_base p e) * u.val) ^ 2 = t := by
  have eq : disc r * (p.rawMap s * (h.jacobian k (over_base p e) * u.val) ^ 2) = disc r * t := by
    rw [ht, ← mul_assoc, ← disc_pull p e, ← map_mul, hs, numerator_pull p e h k u hu]
  funext x
  exact (mul_cancel_left_mem_nonZeroDivisors ((cuts_disc r).regular hd x)).mp (congrFun eq x)

lemma frame_exists (h : SmoothN (q ≫ πX) 3) (hd : (branchDiv q).IsCartier)
    (c : Cuts (branchDiv q) (logLine q ^ 2) (numerator q h)) :
    ∃ s : Z.Rawˣ, (logLine q ^ 2).Reg s.val ∧ disc q * s.val = numerator q h := by
  simpa only [div_one] using (cuts_disc q).exists_iso c hd

/-- Pulling the two normalized chart frames to any common étale open yields
exactly the same section, including along the exceptional locus. -/
theorem overlap_compatibility (p : ∀ i, W ⟶ YSpec i) [∀ i, Etale (p i)]
    (e : ∀ i, p i ≫ contraction i = r) (h : ∀ i, SmoothN (πY i) 3)
    (k : SmoothN (r ≫ πX) 3) (s : ∀ i, (YSpec i).Rawˣ)
    (hs : ∀ i, disc (contraction i) * (s i).val = (topForm i (h i) * cartierSection (E i)) ^ 2) :
    ∃ u : Axis → W.Rawˣ,
      (∀ i, (cartierLine (exc r) / (p i).lineMap (cartierLine (E i))).Reg (u i).val ∧
        (p i).rawMap (cartierSection (E i)) * (u i).val = cartierSection (exc r)) ∧
      (p .a).rawMap (s .a).val * ((h .a).jacobian k (over_base (p .a) (e .a)) * (u .a).val)^2 =
      (p .b).rawMap (s .b).val * ((h .b).jacobian k (over_base (p .b) (e .b)) * (u .b).val)^2 := by
  have he (i : Axis) : (exc (contraction i)).IsCartier := by rw [exc_chart]; exact E_cartier i
  have hr : (exc r).IsCartier := by
    rw [← exc_pull (p .a) (e .a)]
    exact (he .a).comap _
  have hd : (branchDiv r).IsCartier := by
    rw [← branch_pull (p .a) (e .a)]
    exact (Delta_cartier .a (h .a)).comap _
  choose u hu heq using fun i => cartier_change (p i) (e i) (he i) hr
  refine ⟨u, fun i => ?_, ?_⟩
  · rw [← exc_chart]
    exact ⟨hu i, heq i⟩
  · have eq (i : Axis) : disc r * ((p i).rawMap (s i).val *
        ((h i).jacobian k (over_base (p i) (e i)) * (u i).val)^2) = numerator r k := by
      rw [← mul_assoc, ← disc_pull (p i) (e i), ← map_mul, hs, ← chart_square]
      exact numerator_pull (p i) (e i) (h i) k (u i) (heq i)
    exact frame_pull (p .a) (e .a) (h .a) k hd ((hs .a).trans (chart_square .a _).symm)
      (eq .b) (u .a) (heq .a)

/-- Descent of the equality of Cartier ideals. There is no cancellation of a
rational function in an unspecified function field. -/
private lemma stalk_descent (p : W ⟶ Z) [Etale p] (e : p ≫ q = r)
    (h : SmoothN (q ≫ πX) 3) (k : SmoothN (r ≫ πX) 3) (he : (exc q).IsCartier)
    (hc : Cuts (branchDiv r) (logLine r ^ 2) (numerator r k)) (x : W) :
    (branchDiv q).stalk (p x) = Ideal.span {numerator q h (p x)} := by
  have hr : (exc r).IsCartier := by rw [← exc_pull p e]; exact he.comap _
  obtain ⟨u, -, hu⟩ := cartier_change p e he hr
  have hz := (cuts_disc r).stalk x
  rw [hc.stalk x, ← numerator_pull p e h k u hu, Pi.mul_apply, Pi.pow_apply, Pi.mul_apply,
    Ideal.span_singleton_mul_right_unit (((h.isUnit_jacobian k (over_base p e) (p.etaleAt x)).mul
      (Pi.isUnit_iff.mp u.isUnit x)).pow 2), ← disc_pull p e,
    Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply] at hz
  rw [(cuts_disc q).stalk (p x)]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_of_mapOs_dvd p x (Ideal.span_singleton_le_span_singleton.mp hz.ge)))
    (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_of_mapOs_dvd p x (Ideal.span_singleton_le_span_singleton.mp hz.le)))

end Descent

section Global
variable {Z : Scheme.{0}} (q : Z ⟶ Sp D) (j : ∀ i, YSpec i ⟶ Z)
  [∀ i, IsOpenImmersion (j i)] (e : ∀ i, j i ≫ q = contraction i)
  (cover : ∀ z : Z, ∃ i, ∃ x : YSpec i, j i x = z)
include j e cover

lemma smooth_of_charts (h : ∀ i, SmoothN (πY i) 3) : SmoothN (q ≫ πX) 3 := by
  have ho (i : Axis) : SmoothN (j i ≫ q ≫ πX) 3 := by
    rw [over_base (j i) (e i)]
    exact h i
  have hs : Smooth (q ≫ πX) := by
    apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro z
    obtain ⟨i, x, rfl⟩ := cover z
    have := (ho i).smooth
    exact ((j i ≫ q ≫ πX).smoothAt x).of_open
  refine ⟨hs, fun z => ?_⟩
  obtain ⟨i, x, rfl⟩ := cover z
  simpa only [(j i).rdim_comp, (j i).rdim_of_etale, zero_add] using (ho i).rdim x

lemma exc_of_charts : (exc q).IsCartier := by
  apply isCartier_of_openImmersion
  intro z
  obtain ⟨i, x, rfl⟩ := cover z
  refine ⟨_, j i, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [exc_pull (j i) (e i), exc_chart]
  exact E_cartier i

lemma branch_of_charts (h : ∀ i, SmoothN (πY i) 3) : (branchDiv q).IsCartier := by
  apply isCartier_of_openImmersion
  intro z
  obtain ⟨i, x, rfl⟩ := cover z
  refine ⟨_, j i, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [branch_pull (j i) (e i)]
  exact Delta_cartier i (h i)

lemma cuts_of_charts (h : ∀ i, SmoothN (πY i) 3) :
    Cuts (branchDiv q) (logLine q ^ 2) (numerator q (smooth_of_charts q j e cover h)) := by
  have he := exc_of_charts q j e cover
  refine ⟨reg_numerator _ _ he, fun z => ?_⟩
  obtain ⟨i, x, rfl⟩ := cover z
  exact stalk_descent (j i) (e i) _ (h i) he (chart_cuts i (h i)) x

end Global

/-! ## The actual transition map, including directions above the vertex -/

/-- Clearing denominators gives a homomorphism even when neither structural
map into the two chart rings is injective. -/
private lemma extend_chart {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (f : R →+* S) (g : R →+* A) (r : R) (hr : g r ∈ A⁰)
    (hf : Function.Injective (Localization.awayMap f r))
    (data : ∀ x : S, ∃ (n : ℕ) (c : R) (y : A), f c = f r ^ n * x ∧ g c = g r ^ n * y) :
    ∃ φ : S →+* A, ∀ a, φ (f a) = g a := by
  have rel (a b : R) (h : f a = f b) : g a = g b := by
    obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp hf (a-b) (by rw [map_sub, h, sub_self])
    have hz := congrArg g hn
    rw [map_mul, map_pow, map_sub, map_zero] at hz
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp (pow_mem hr n)) _ hz)
  choose n c φ h k using data
  have value (x : S) (m : ℕ) (b : R) (e : f b = f r ^ m * x) : g b = g r ^ m * φ x := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hr (n x))).mp
    have t := rel (r ^ n x * b) (r ^ m * c x) (by
      rw [map_mul, map_mul, map_pow, map_pow, e, h, mul_left_comm])
    rw [map_mul, map_mul, map_pow, map_pow, k, mul_left_comm] at t
    exact t
  have base_value (a) : φ (f a) = g a := by
    simpa only [pow_zero, one_mul] using (value (f a) 0 a (by simp)).symm
  refine ⟨{ toFun := φ
            map_zero' := by simpa using base_value 0
            map_one' := by simpa using base_value 1
            map_add' := ?_
            map_mul' := ?_ }, base_value⟩
  · intro x y
    have t := value (x*y) (n x + n y) (c x * c y) (by rw [map_mul, h, h, pow_add]; ring)
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hr (n x + n y))).mp
    rw [← t, map_mul, k, k, pow_add]
    ring
  · intro x y
    have t := value (x+y) (n x + n y) (r ^ n y * c x + r ^ n x * c y) (by
      simp only [map_add, map_mul, map_pow, h, pow_add]; ring)
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hr (n x + n y))).mp
    rw [← t, map_add, map_mul, map_mul, map_pow, map_pow, k, k, pow_add]
    ring

section Rings
variable (i j : Axis)
local instance glueChartRing (l : Axis) : CommRing (Resolution.Chart l) := (chart l).toCommRing
local instance glueFixedRing (l : Axis) : CommRing (Downstairs l) := (fixed l).toCommRing

/-- Either `1`, `b/a` or `a/b` on the indicated invariant chart. -/
def ratio : Downstairs i :=
  match j with
  | .a => ⟨direction i .a, Subtype.ext (localizedAction_fraction i .a)⟩
  | .b => ⟨direction i .b, Subtype.ext (localizedAction_fraction i .b)⟩

lemma ratio_eq : resolve i (axis i) * ratio i j = resolve i (axis j) := by
  cases j
  · exact Subtype.ext (radial_direction i .a)
  · exact Subtype.ext (radial_direction i .b)

private lemma divisibility (x : Resolution.Chart i) :
    ∃ (n : ℕ) (c : Cover parameter), Resolution.pullback i c =
      Resolution.pullback i (axis i).val ^ n * x ∧
      Resolution.pullback j (axis j).val ^ n ∣ Resolution.pullback j c := by
  obtain ⟨x,hx⟩ := x
  let f := Resolution.pullback i
  let g := Resolution.pullback j
  have axis_dvd : g (axis j).val ∣ g (axis i).val :=
    ⟨(ratio j i).val, congrArg Subtype.val (ratio_eq j i).symm⟩
  refine Algebra.adjoin_induction (s := Set.range (fraction i)) (R := Cover parameter)
    (p := fun z hz => ∃ (n : ℕ) (c : Cover parameter), f c =
      f (axis i).val ^ n * (⟨z,hz⟩ : Resolution.Chart i) ∧ g (axis j).val ^ n ∣ g c)
        ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k,rfl⟩
    refine ⟨1, component k, ?_, ?_⟩
    · rw [pow_one]; exact (radial_direction i k).symm
    · rw [pow_one]; exact ⟨direction j k, (radial_direction j k).symm⟩
  · intro a
    exact ⟨0, a, by rw [pow_zero, one_mul]; rfl, by rw [pow_zero]; exact one_dvd _⟩
  · rintro a b ha hb ⟨n,c,hc,dc⟩ ⟨m,d,hd,dd⟩
    refine ⟨n+m, (axis i).val^m * c + (axis i).val^n * d, ?_, ?_⟩
    · change _ = _ * ((⟨a,ha⟩ : Resolution.Chart i) + ⟨b,hb⟩)
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hc, hd, pow_add]
      ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
      exact dvd_add (by rw [mul_comm (g (axis j).val ^ n)]; exact mul_dvd_mul (pow_dvd_pow_of_dvd axis_dvd m) dc)
        (mul_dvd_mul (pow_dvd_pow_of_dvd axis_dvd n) dd)
  · rintro a b ha hb ⟨n,c,hc,dc⟩ ⟨m,d,hd,dd⟩
    refine ⟨n+m, c*d, ?_, ?_⟩
    · change _ = _ * ((⟨a,ha⟩ : Resolution.Chart i) * ⟨b,hb⟩)
      rw [map_mul, hc, hd, pow_add]
      ring
    · rw [map_mul, pow_add]; exact mul_dvd_mul dc dd

private lemma radial_regular : resolve i (axis i) ∈ (Downstairs i)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  exact Subtype.ext (radial_cancel i (y := 0) ((congrArg Subtype.val hx).trans (mul_zero _).symm))

/-- A single invariant numerator works on both charts, after clearing a
possible further power of the first axis before localization. -/
private lemma common_num (x : Downstairs i) :
    ∃ (n : ℕ) (c : QuotientRing), resolve i c = resolve i (axis i)^n * x ∧
      resolve j (axis j)^n ∣ resolve j c := by
  obtain ⟨n, c, hc, hd⟩ := divisibility i j x.val
  have he : Resolution.pullback i (reflection parameter c) = Resolution.pullback i c := by
    rw [← equivariant, hc, map_mul, map_pow, equivariant,
      show reflection parameter (axis i).val = (axis i).val from (axis i).property,
      show action i x.val = x.val from x.property]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (axis i).val (S := Ambient i)
    (a := reflection parameter c) (b := c) (congrArg Subtype.val he)
  let b : QuotientRing := ⟨(axis i).val^k * c, by
    change reflection parameter ((axis i).val ^ k * c) = (axis i).val ^ k * c
    rw [map_mul, map_pow, show reflection parameter (axis i).val = (axis i).val from
      (axis i).property, hk]⟩
  refine ⟨k+n, b, Subtype.ext ?_, ?_⟩
  · change Resolution.pullback i ((axis i).val ^ k * c) =
      Resolution.pullback i (axis i).val ^ (k+n) * x.val
    rw [map_mul, map_pow, hc, pow_add, mul_assoc]
  · have dv : (resolve j (axis j)).val ^ (k+n) ∣ (resolve j b).val := by
      change _ ∣ Resolution.pullback j ((axis i).val^k * c)
      rw [map_mul, map_pow, pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd
        (show (resolve j (axis j)).val ∣ Resolution.pullback j (axis i).val from
          ⟨(ratio j i).val, congrArg Subtype.val (ratio_eq j i).symm⟩) k) hd
    obtain ⟨y, hy⟩ := dv
    have fixed_val (a : QuotientRing) : action j (resolve j a).val = (resolve j a).val :=
      (resolve j a).property
    have fy : action j y = y := by
      have reg : (resolve j (axis j)).val ∈ (Resolution.Chart j)⁰ := by
        rw [mem_nonZeroDivisors_iff_left]
        intro z hz
        exact radial_cancel j (y := 0) (hz.trans (mul_zero _).symm)
      apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem reg (k+n))).mp
      have hy' := congrArg (action j) hy
      rw [map_mul, map_pow, fixed_val, fixed_val] at hy'
      exact hy'.symm.trans hy
    exact ⟨⟨y,fy⟩, Subtype.ext hy⟩

abbrev Joint := Localization.Away (ratio i j)

def inclusion : Downstairs i →+* Joint i j := algebraMap _ _

def source : QuotientRing →+* Joint i j := (inclusion i j).comp (resolve i)

private lemma source_regular : source i j (axis i) ∈ (Joint i j)⁰ :=
  IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (ratio i j)) (Joint i j)
    (radial_regular i)

lemma source_ratio : source i j (axis i) * inclusion i j (ratio i j) = source i j (axis j) := by
  rw [source, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ratio_eq]

lemma ratio_unit : IsUnit (inclusion i j (ratio i j)) := IsLocalization.Away.algebraMap_isUnit _

private lemma other_regular : source i j (axis j) ∈ (Joint i j)⁰ := by
  rw [← source_ratio]
  exact mul_mem (source_regular i j) (ratio_unit i j).mem_nonZeroDivisors

private lemma exists_change :
    ∃ φ : Downstairs j →+* Joint i j, ∀ a, φ (resolve j a) = source i j a := by
  apply extend_chart (resolve j) (source i j) (axis j) (other_regular i j)
    (resolve_away_bijective j).1
  intro x
  obtain ⟨n, c, hc, hd⟩ := common_num j i x
  refine ⟨n, c, ?_⟩
  have dv : (source i j (axis j))^n ∣ source i j c := by
    rw [← source_ratio, mul_pow]
    exact (associated_mul_unit_right _ _ ((ratio_unit i j).pow n)).dvd_iff_dvd_left.mp (by
      rw [source, RingHom.comp_apply, RingHom.comp_apply, ← map_pow]
      exact map_dvd (inclusion i j) hd)
  obtain ⟨y,hy⟩ := dv
  exact ⟨y, hc, hy⟩

private def changeMap : Downstairs j →+* Joint i j := (exists_change i j).choose

private lemma change_resolve (a : QuotientRing) : changeMap i j (resolve j a) = source i j a :=
  (exists_change i j).choose_spec a

private lemma ratio_inverse : changeMap i j (ratio j i) * inclusion i j (ratio i j) = 1 := by
  apply (mul_cancel_left_mem_nonZeroDivisors (source_regular i j)).mp
  rw [mul_one, mul_comm (changeMap i j _), ← mul_assoc, source_ratio, ← change_resolve i j,
    ← map_mul, ratio_eq, change_resolve]

/-- Coordinate transition on the two localizations at reciprocal slopes. -/
def transition : Joint j i →+* Joint i j :=
  IsLocalization.Away.lift (ratio j i) (g := changeMap i j) (IsUnit.of_mul_eq_one _ (ratio_inverse i j))

lemma transition_incl (x : Downstairs j) : transition i j (inclusion j i x) = changeMap i j x :=
  IsLocalization.Away.lift_eq (ratio j i) (g := changeMap i j) _ x

lemma transition_source (x : QuotientRing) : transition i j (source j i x) = source i j x := by
  change transition i j (inclusion j i (resolve j x)) = _
  rw [transition_incl, change_resolve]

lemma transition_ratio : transition i j (inclusion j i (ratio j i)) * inclusion i j (ratio i j) = 1 := by
  rw [transition_incl, ratio_inverse]

lemma transition_comp : (transition i j).comp (transition j i) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ratio i j))
  apply RingHom.ext
  intro x
  change transition i j (transition j i (inclusion i j x)) = inclusion i j x
  obtain ⟨c,n,hc⟩ := Localization.awayMap_surjective_iff.mp (resolve_away_bijective i).2 x
  have hx : source i j c = source i j (axis i)^n * inclusion i j x := by
    simp only [source, RingHom.comp_apply, hc, map_mul, map_pow]
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem (source_regular i j) n)).mp
  have he := congrArg (transition i j) (congrArg (transition j i) hx)
  rw [transition_source, transition_source, map_mul, map_pow, transition_source,
    map_mul, map_pow, transition_source, hx] at he
  exact he.symm

lemma transition_iso : IsIso (Sp.map (transition i j)) :=
  ⟨⟨Sp.map (transition j i), by rw [← Sp.map_comp, transition_comp, Sp.map_id],
    by rw [← Sp.map_comp, transition_comp, Sp.map_id]⟩⟩

lemma incl_open : IsOpenImmersion (Sp.map (inclusion i j)) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (Downstairs i) (Localization.Away (ratio i j)))))
  infer_instance

/-- Both arrows out of the same overlap ring are open immersions on spectra. -/
def arm : ∀ k, Sp (Joint .a .b) ⟶ Sp (Downstairs k)
  | .a => Sp.map (inclusion .a .b)
  | .b => Sp.map (transition .a .b) ≫ Sp.map (inclusion .b .a)

lemma arm_open (k : Axis) : IsOpenImmersion (arm k) := by
  cases k with
  | a => exact incl_open .a .b
  | b =>
    have := transition_iso .a .b
    have := incl_open .b .a
    rw [arm]
    infer_instance

lemma arm_comm (k : Axis) : arm k ≫ resolutionMap k = Sp.map (source .a .b) := by
  cases k with
  | a => exact (Sp.map_comp (inclusion .a .b) (resolve .a)).symm
  | b =>
    change (Sp.map (transition .a .b) ≫ Sp.map (inclusion .b .a)) ≫ Sp.map (resolve .b) = _
    rw [Category.assoc, ← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (transition_source .a .b))

end Rings

/-! ## The glued complex scheme and its contraction -/

attribute [local instance] glueChartRing glueFixedRing

private lemma pushout_covers {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : ↑(pushout f g)) :
    x ∈ Set.range (pushout.inl f g) ∨ x ∈ Set.range (pushout.inr f g) := by
  obtain ⟨i,y,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  rcases i with _ | (_ | _)
  · left
    refine ⟨f y, ?_⟩
    change (f ≫ colimit.ι (span f g) WalkingSpan.left) y = _
    have h : f ≫ colimit.ι (span f g) WalkingSpan.left =
        colimit.ι (span f g) WalkingSpan.zero := colimit.w (span f g) (.init WalkingPair.left)
    rw [h]
  · exact Or.inl ⟨y,rfl⟩
  · exact Or.inr ⟨y,rfl⟩

/-- The complex base change of the `b/a` principal open, including `a=b=0`. -/
def Overlap : Scheme := Limits.pullback (Sp.map (source .a .b)) base

def overlapDown : Overlap ⟶ Sp D := pullback.snd (Sp.map (source .a .b)) base

def overlapMap : Overlap ⟶ Sp (Joint .a .b) := pullback.fst (Sp.map (source .a .b)) base

def leg (i : Axis) : Overlap ⟶ YSpec i :=
  pullback.lift (f := resolutionMap i) (g := base) (overlapMap ≫ arm i) overlapDown
    (by rw [Category.assoc, arm_comm]; exact pullback.condition)

lemma leg_comm (i : Axis) : leg i ≫ contraction i = overlapDown := pullback.lift_snd _ _ _

lemma leg_cartesian (i : Axis) : IsPullback overlapMap (leg i) (arm i) (chartMap i) := by
  have outer : IsPullback overlapMap (leg i ≫ contraction i) (arm i ≫ resolutionMap i) base := by
    rw [arm_comm i, leg_comm i]
    exact IsPullback.of_hasPullback _ _
  exact outer.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

instance leg_open (i : Axis) : IsOpenImmersion (leg i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (leg_cartesian i) (arm_open i)

/-- The two quotient charts glued along their actual principal opens. -/
def Resolved : Scheme := pushout (leg .a) (leg .b)

def attachChart : ∀ i, YSpec i ⟶ Resolved
  | .a => pushout.inl (leg .a) (leg .b)
  | .b => pushout.inr (leg .a) (leg .b)

instance attachChart_open (i : Axis) : IsOpenImmersion (attachChart i) := by
  cases i
  · change IsOpenImmersion (colimit.ι (span (leg .a) (leg .b)) WalkingSpan.left)
    infer_instance
  · change IsOpenImmersion (colimit.ι (span (leg .a) (leg .b)) WalkingSpan.right)
    infer_instance

lemma chart_cover (z : Resolved) : ∃ i, ∃ x : YSpec i, attachChart i x = z := by
  rcases pushout_covers (leg .a) (leg .b) z with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact ⟨.a, x, hx⟩
  · exact ⟨.b, x, hx⟩

lemma glued_overlap : leg .a ≫ attachChart .a = leg .b ≫ attachChart .b := pushout.condition

def blowdown : Resolved ⟶ Sp D :=
  pushout.desc (contraction .a) (contraction .b) ((leg_comm .a).trans (leg_comm .b).symm)

lemma attach_comm (i : Axis) : attachChart i ≫ blowdown = contraction i := by
  cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem exceptional_cartier : (exc blowdown).IsCartier :=
  exc_of_charts blowdown attachChart attach_comm chart_cover

variable (h : ∀ i, SmoothN (πY i) 3)
include h

theorem smooth_glued : SmoothN (blowdown ≫ πX) 3 :=
  smooth_of_charts blowdown attachChart attach_comm chart_cover h

theorem discriminant_cartier : (branchDiv blowdown).IsCartier :=
  branch_of_charts blowdown attachChart attach_comm chart_cover h

/-- The squared ordered volume times twice the exceptional divisor cuts out
exactly the pulled-back discriminant on the glued scheme. -/
theorem global_bicanonical_cuts : Cuts (branchDiv blowdown)
    (logLine blowdown ^ 2) (numerator blowdown (smooth_glued h)) :=
  cuts_of_charts blowdown attachChart attach_comm chart_cover h

/-- A global normalized frame on the concrete gluing. -/
theorem global_log_bicanonical_frame :
    ∃ w : Resolved.Rawˣ, (logLine blowdown ^ 2).Reg w.val ∧
      disc blowdown * w.val = numerator blowdown (smooth_glued h) :=
  frame_exists (smooth_glued h) (discriminant_cartier h) (global_bicanonical_cuts h)

/-- Global triviality of `2(K_Y + E)` for the glued complex quotient charts. -/
theorem global_log_bicanonical_trivial :
    ((canonical (blowdown ≫ πX) * cartierLine (exc blowdown)) ^ 2).Isomorphic 1 :=
  (global_bicanonical_cuts h).isomorphic (cuts_disc blowdown) (discriminant_cartier h)

theorem smooth_overlap : SmoothN (overlapDown ≫ πX) 3 := by
  rw [← over_base (leg .a) (leg_comm .a)]
  exact (h .a).precomp (leg .a)

/-- On the actual complex overlap one can choose the normalized logarithmic
frames from `ConeDiscrepancy` on both charts. Their pullbacks are equal after
the cotangent determinant and the Cartier-section identifications. -/
theorem compatible_frames :
    ∃ (s : ∀ i, (YSpec i).Rawˣ) (u : Axis → Overlap.Rawˣ),
      (∀ i, ((canonical (πY i) * cartierLine (E i))^2).Reg (s i).val ∧
        disc (contraction i) * (s i).val = (topForm i (h i) * cartierSection (E i))^2) ∧
      (∀ i, (cartierLine (exc overlapDown) / (leg i).lineMap (cartierLine (E i))).Reg (u i).val ∧
        (leg i).rawMap (cartierSection (E i)) * (u i).val = cartierSection (exc overlapDown)) ∧
      (leg .a).rawMap (s .a).val *
        ((h .a).jacobian (smooth_overlap h) (over_base (leg .a) (leg_comm .a)) * (u .a).val)^2 =
      (leg .b).rawMap (s .b).val *
        ((h .b).jacobian (smooth_overlap h) (over_base (leg .b) (leg_comm .b)) * (u .b).val)^2 := by
  choose s hs hs' using fun i => log_bicanonical_frame i (h i)
  obtain ⟨u, hu, eq⟩ := overlap_compatibility leg leg_comm h (smooth_overlap h) s hs'
  exact ⟨s, u, fun i => ⟨hs i, hs' i⟩, hu, eq⟩

/-- Restriction of the global frame is the specified normalized local frame,
not just a unit multiple of it. The two comparison units are specified. -/
theorem global_frame_restrict (i : Axis) (w : Resolved.Rawˣ) (s : (YSpec i).Rawˣ)
    (hw : disc blowdown * w.val = numerator blowdown (smooth_glued h))
    (hs : disc (contraction i) * s.val = (topForm i (h i) * cartierSection (E i)) ^ 2) :
    ∃ u : (YSpec i).Rawˣ,
      (cartierLine (E i) / (attachChart i).lineMap (cartierLine (exc blowdown))).Reg u.val ∧
      (attachChart i).rawMap (cartierSection (exc blowdown)) * u.val = cartierSection (E i) ∧
      (attachChart i).rawMap w.val *
        ((smooth_glued h).jacobian (h i) (over_base (attachChart i) (attach_comm i)) * u.val)^2 = s.val := by
  have he : (exc (contraction i)).IsCartier := by rw [exc_chart]; exact E_cartier i
  obtain ⟨u, hu, eu⟩ := cartier_change (attachChart i) (attach_comm i) exceptional_cartier he
  refine ⟨u, ?_, ?_, frame_pull (attachChart i) (attach_comm i) (smooth_glued h) (h i)
    (Delta_cartier i (h i)) hw (hs.trans (chart_square i _).symm) u eu⟩
  · rw [← exc_chart]; exact hu
  · rw [← exc_chart]; exact eu

omit h in
private lemma exact_pole {A : Type} [CommRing A] (d s e w : A) (hd : d ∈ A⁰)
    (hu : IsUnit w) (he : ¬IsUnit e) (hw : d * w = (s * e)^2) (n : ℕ) :
    d ∣ s^2 * e^n ↔ 2 ≤ n := by
  rw [mul_pow] at hw
  constructor
  · rintro ⟨b, hb⟩
    by_contra hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ 2 by omega)
    have hh : w = b * (e * e^m) := by
      apply (mul_cancel_left_mem_nonZeroDivisors hd).mp
      rw [hw, show e^2 = e^n * (e * e^m) by rw [hm, pow_add, pow_succ, mul_assoc],
        ← mul_assoc, hb, mul_assoc]
    rw [hh, IsUnit.mul_iff, IsUnit.mul_iff] at hu
    exact he hu.2.1
  · intro hn
    exact (show d ∣ s^2 * e^2 from ⟨w, hw.symm⟩).trans (mul_dvd_mul_left _ (pow_dvd_pow e hn))

/-- In every stalk on the exceptional divisor, multiplying the normalized
square by the `n`-th power of its Cartier equation removes the pole exactly
for `n ≥ 2`. No avoidance of the branch divisor is required. -/
theorem global_exceptional_pole (z : Resolved) (hz : z ∈ (exc blowdown).support) (n : ℕ) :
    disc blowdown z ∣ vol blowdown (smooth_glued h) z ^ 2 * cartierSection (exc blowdown) z ^ n ↔
      2 ≤ n := by
  obtain ⟨w, -, hw⟩ := global_log_bicanonical_frame h
  exact exact_pole _ _ _ _ ((cuts_disc blowdown).regular (discriminant_cartier h) z)
    (Pi.isUnit_iff.mp w.isUnit z) (fun hu => (cuts_cartier exceptional_cartier).isUnit_iff.mp hu hz)
    (congrFun hw z) n

end Q478.Cone.QuotientModel.Resolution.ComplexCharts.Glue
end
