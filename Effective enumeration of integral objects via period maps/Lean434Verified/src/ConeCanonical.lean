import Q478.LegendreProduct
import Mathlib.Analysis.Meromorphic.Order

/-!
# Local residue orders on the two cone charts of §7

Use the actual blowdown `scale` before the finite quotient. On each chart one of
`a,b` is the radius downstairs. Of the three other coordinates, take one free
coordinate and use the other two in the Jacobian minor of the quadrics. The
coefficient of the pulled-back complete intersection residue is the differential
of the three free outputs in determinant form divided by this minor.
-/

noncomputable section
namespace Q478.Cone.Canonical
open Q478.Twelve.LegendreProduct.Cone

set_option maxHeartbeats 500000

/-- The complementary base coordinate `u` and the two signed coordinates. -/
inductive Slot where
  | u | c | d

def next : Slot → Slot
  | .u => .c
  | .c => .d
  | .d => .u

def basis (i : Bool) : Slot → Upstairs
  | .u => if i then ((0,0,1),0,0) else ((0,1,0),0,0)
  | .c => ((0,0,0),1,0)
  | .d => ((0,0,0),0,1)

def firstQuad (p : Upstairs) : ℂ := p.2.1^2 - (p.1.2.1^2 + p.1.2.2^2)
def secondQuad (p : Upstairs) : ℂ := p.2.2^2 - (p.1.2.1^2 + 2*p.1.2.2^2)

def partialAt (f : Upstairs → ℂ) (p v : Upstairs) : ℂ :=
  deriv (fun z : ℂ ↦ f (p + z • v)) 0

private theorem sq_line (x v : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x + z*v)^2) (2*x*v) 0 := by
  simpa using! (((hasDerivAt_id' (0 : ℂ)).mul_const v).const_add x).pow 2

private theorem first_partial (p v : Upstairs) : partialAt firstQuad p v =
    2*p.2.1*v.2.1 - (2*p.1.2.1*v.1.2.1 + 2*p.1.2.2*v.1.2.2) :=
  ((sq_line p.2.1 v.2.1).sub ((sq_line p.1.2.1 v.1.2.1).add (sq_line p.1.2.2 v.1.2.2))).deriv

private theorem second_partial (p v : Upstairs) : partialAt secondQuad p v =
    2*p.2.2*v.2.2 - (2*p.1.2.1*v.1.2.1 + 2*(2*p.1.2.2*v.1.2.2)) :=
  ((sq_line p.2.2 v.2.2).sub ((sq_line p.1.2.1 v.1.2.1).add
    ((sq_line p.1.2.2 v.1.2.2).const_mul 2))).deriv

/-- The two eliminated coordinates follow the free one in cyclic order. -/
def minor (i : Bool) (j : Slot) (p : Upstairs) : ℂ :=
  let v := basis i (next j)
  let w := basis i (next (next j))
  (!![partialAt firstQuad p v, partialAt firstQuad p w;
      partialAt secondQuad p v, partialAt secondQuad p w]).det

theorem minor_scale (i : Bool) (j : Slot) (p : Upstairs) (r : ℂ) :
    minor i j (scale r p) = r^2 * minor i j p := by
  simp only [minor, Matrix.det_fin_two_of, first_partial, second_partial, scale]
  ring

/-- No direction of the exceptional curve is omitted, including `c*d = 0`. -/
theorem exists_minor {i : Bool} {p : Upstairs} (hn : normalized i p)
    (hq : Quadrics p.1.2.1 p.1.2.2 p.2.1 p.2.2) : ∃ j, minor i j p ≠ 0 := by
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  change c^2 = a^2 + b^2 ∧ d^2 = a^2 + 2*b^2 at hq
  by_contra! h
  have hu := h .u
  have hc := h .c
  have hd := h .d
  cases i <;> simp [normalized] at hn <;> subst_vars <;>
    simp [minor, Matrix.det_fin_two_of, first_partial, second_partial, next, basis,
      mul_eq_zero] at hu hc hd <;> grind

def base (i : Bool) (p : Upstairs) := if i then p.1.2.1 else p.1.2.2

def free (i : Bool) (j : Slot) (p : Upstairs) : ℂ :=
  match j with
  | .u => if i then p.1.2.2 else p.1.2.1
  | .c => p.2.1
  | .d => p.2.2

abbrev Triple := ℂ × ℂ × ℂ

/-- The outputs `(t,axis,free)` of the ambient blowdown as we vary the three
free inputs. Neither eliminated coordinate enters any of these outputs. -/
def outputs (i : Bool) (j : Slot) (p : Upstairs) (r : ℂ) (x : Triple) : Triple :=
  let v : Upstairs := ((1,0,0),0,0)
  let y := scale (r+x.2.1) (p + x.1 • v + x.2.2 • basis i j)
  (y.1.1, base i y, free i j y)

private theorem outputs_eq {i : Bool} (j : Slot) {p : Upstairs} (hn : normalized i p)
    (r : ℂ) (x : Triple) : outputs i j p r x =
      (p.1.1 + x.1, r + x.2.1, (r + x.2.1) * (free i j p + x.2.2)) := by
  cases i <;> cases j <;> simp [normalized] at hn <;>
    simp [outputs, scale, base, free, basis, hn]

/-- Evaluation of the top differential on the three coordinate vectors. -/
def jac (f : Triple → Triple) : ℂ :=
  let a := deriv (fun z : ℂ ↦ f (z,0,0)) 0
  let b := deriv (fun z : ℂ ↦ f (0,z,0)) 0
  let c := deriv (fun z : ℂ ↦ f (0,0,z)) 0
  (!![a.1, b.1, c.1; a.2.1, b.2.1, c.2.1; a.2.2, b.2.2, c.2.2]).det

theorem jac_outputs {i : Bool} (j : Slot) {p : Upstairs} (hn : normalized i p) (r : ℂ) :
    jac (outputs i j p r) = r := by
  let u := free i j p
  have h1 := (hasDerivAt_id' (0 : ℂ)).const_add p.1.1
  have h2 := (hasDerivAt_id' (0 : ℂ)).const_add r
  have h3 := (hasDerivAt_id' (0 : ℂ)).const_add u
  have ha : deriv (fun z : ℂ ↦ outputs i j p r (z,0,0)) 0 = (1,0,0) := by
    simp only [outputs_eq j hn, add_zero]
    exact (h1.prodMk ((hasDerivAt_const (0 : ℂ) r).prodMk (hasDerivAt_const _ (r*u)))).deriv
  have hb : deriv (fun z : ℂ ↦ outputs i j p r (0,z,0)) 0 = (0,1,u) := by
    simp only [outputs_eq j hn, add_zero]
    simpa using! ((hasDerivAt_const (0 : ℂ) p.1.1).prodMk (h2.prodMk (h2.mul_const u))).deriv
  have hc : deriv (fun z : ℂ ↦ outputs i j p r (0,0,z)) 0 = (0,0,r) := by
    simp only [outputs_eq j hn, add_zero]
    simpa using! ((hasDerivAt_const (0 : ℂ) p.1.1).prodMk
      ((hasDerivAt_const _ r).prodMk (h3.const_mul r))).deriv
  simp [jac, ha, hb, hc, Matrix.det_fin_three]

/-- Local residue coefficient in the coordinate order `(t,axis,free,next,next²)`.
Changing the order of the ambient coordinates only affects the orientation sign.
At the pole we use Lean's total division. The order only sees the punctured germ. -/
def residueCoeff (i : Bool) (j : Slot) (p : Upstairs) (r : ℂ) : ℂ :=
  jac (outputs i j p r) / minor i j (scale r p)

/-- At every exceptional direction on either chart of the resolved double cover,
the local residue coefficient has a simple radial pole and its square a double pole. -/
theorem residue_orders {i : Bool} {p : Upstairs} (hp : ((0 : ℂ), p) ∈ chartCover i) :
    ∃ j : Slot, minor i j p ≠ 0 ∧
      meromorphicOrderAt (residueCoeff i j p) 0 = (-1 : WithTop ℤ) ∧
      meromorphicOrderAt ((residueCoeff i j p) ^ 2) 0 = (-2 : WithTop ℤ) := by
  classical
  obtain ⟨j, hj⟩ := exists_minor (i := i) (p := p) hp.1 hp.2.1
  refine ⟨j, hj, ?_⟩
  have E : residueCoeff i j p = (id : ℂ → ℂ) / (id ^ 2 * (fun _ : ℂ ↦ minor i j p)) := by
    funext r
    simp only [residueCoeff, jac_outputs j (show normalized i p from hp.1), minor_scale,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
  have h : MeromorphicAt (id : ℂ → ℂ) 0 := analyticAt_id.meromorphicAt
  have hc := MeromorphicAt.const (minor i j p) (0 : ℂ)
  have hd := (h.pow 2).mul hc
  have ho : meromorphicOrderAt (residueCoeff i j p) 0 = (-1 : WithTop ℤ) := by
    rw [E, meromorphicOrderAt_div h hd, meromorphicOrderAt_mul (h.pow 2) hc,
      meromorphicOrderAt_pow h, meromorphicOrderAt_id, meromorphicOrderAt_const]
    norm_num [hj]
    rfl
  refine ⟨ho, ?_⟩
  have hm : MeromorphicAt (residueCoeff i j p) 0 := by rw [E]; exact h.div hd
  rw [meromorphicOrderAt_pow hm, ho]
  norm_num
  rfl

end Q478.Cone.Canonical
end
