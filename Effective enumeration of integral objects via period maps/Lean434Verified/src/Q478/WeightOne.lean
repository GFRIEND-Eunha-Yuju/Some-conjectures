import Q478.HodgeVariation

/-!
# The polarized real plane and its weight-one period domain

In the affine chart `[z:1]` the Hodge filtration has one nontrivial step.
We use the sign convention `i Q(v, v̅) > 0`. The arithmetic group acts on
lines by the actual real matrices, with determinant one.
-/
open UpperHalfPlane Filter Topology Q478.Hodge.HodgeGrading
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
namespace Q478.Twelve.WeightOne
set_option maxHeartbeats 1200000

abbrev V := ℂ × ℂ

def vector (z : ℍ) : V := (z,1)
def bar (v : V) : V := (conj v.1,conj v.2)
def form (v w : V) : ℂ := v.2 * w.1 - v.1 * w.2
def line (z : ℍ) : Submodule ℂ V := ℂ ∙ vector z
def conjugateLine (z : ℍ) : Submodule ℂ V := ℂ ∙ bar (vector z)

theorem mem_line {v : V} {z : ℍ} : v ∈ line z ↔ v.1 = v.2 * (z : ℂ) := by
  rw [line,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    simp [vector]
  · intro e
    exact ⟨v.2,Prod.ext (by simpa [vector] using e.symm) (by simp [vector])⟩

theorem mem_conjugateLine {v : V} {z : ℍ} :
    v ∈ conjugateLine z ↔ v.1 = v.2 * conj (z : ℂ) := by
  rw [conjugateLine,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    simp [bar,vector]
  · intro e
    exact ⟨v.2,Prod.ext (by simpa [bar,vector] using e.symm) (by simp [bar,vector])⟩

theorem conjugate_iff (z : ℍ) (v : V) : bar v ∈ conjugateLine z ↔ v ∈ line z := by
  rw [mem_conjugateLine,mem_line]
  simp [bar, ← map_mul]
  exact (starRingEnd ℂ).injective.eq_iff

theorem line_injective : Function.Injective line := by
  intro z w h
  have hw : vector z ∈ line w := h ▸ Submodule.mem_span_singleton_self (vector z)
  exact UpperHalfPlane.ext (by simpa [vector] using mem_line.mp hw)

theorem split (z : ℍ) : IsCompl (line z) (conjugateLine z) := by
  have hn : (z : ℂ) - conj (z : ℂ) ≠ 0 := by
    have hi : 0 < ((z : ℂ) - conj (z : ℂ)).im := by
      have hz : 0 < (z : ℂ).im := z.im_pos
      rw [Complex.sub_im,Complex.conj_im]; exact sub_pos.mpr (by linarith)
    exact fun h => by rw [h, Complex.zero_im] at hi; exact lt_irrefl _ hi
  constructor
  · rw [Submodule.disjoint_def]
    intro v h1 h2
    have hz : v.2 = 0 := (mul_eq_zero.mp (show v.2 * ((z : ℂ) - conj (z : ℂ)) = 0 by
      rw [mul_sub, ← mem_line.mp h1, ← mem_conjugateLine.mp h2,sub_self])).resolve_right hn
    exact Prod.ext (by rw [mem_line.mp h1,hz,zero_mul]; rfl) hz
  · rw [codisjoint_iff,eq_top_iff]
    intro v _
    let c := (v.1 - v.2 * conj (z : ℂ)) / ((z : ℂ) - conj (z : ℂ))
    refine Submodule.mem_sup.mpr ⟨c • vector z, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), v - c • vector z, ?_, by abel⟩
    rw [mem_conjugateLine]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,vector,smul_eq_mul,mul_one]
    have hc := div_mul_cancel₀ (v.1 - v.2 * conj (z : ℂ)) hn
    change c * ((z : ℂ) - conj (z : ℂ)) = _ at hc
    linear_combination -hc

theorem isotropic {z : ℍ} {v w : V} (hv : v ∈ line z) (hw : w ∈ line z) : form v w = 0 := by
  rw [form,mem_line.mp hv,mem_line.mp hw]
  ring

theorem polarization_formula {z : ℍ} {v : V} (hv : v ∈ line z) :
    Complex.I * form v (bar v) = (↑(2 * z.im * Complex.normSq v.2) : ℂ) := by
  simp only [form,bar,mem_line.mp hv,map_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self]
  have h : conj (z : ℂ) = (z : ℂ) - 2 * z.im * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [h]
  linear_combination -2 * z.im * conj v.2 * v.2 * Complex.I_sq

theorem positive {z : ℍ} {v : V} (hv : v ∈ line z) (hn : v ≠ 0) :
    0 < (Complex.I * form v (bar v)).re := by
  have h : v.2 ≠ 0 := by
    intro e
    apply hn
    exact Prod.ext (by rw [mem_line.mp hv,e,zero_mul]; rfl) e
  rw [polarization_formula hv,Complex.ofReal_re]
  exact mul_pos (mul_pos (by norm_num) z.im_pos) (Complex.normSq_pos.mpr h)

/-- The decreasing Hodge filtration, including both limiting steps. -/
def filtration (l : ℂ → ℍ) (x : ℂ) (p : ℤ) : Submodule ℂ V :=
  if p ≤ 0 then ⊤ else if p = 1 then line (l x) else ⊥

theorem horizontal (l : ℂ → ℍ) (x : ℂ) : HorizontalAt (filtration l) x := by
  intro u p s _ hs
  by_cases hp : p ≤ 1
  · simp [filtration,sub_nonpos.mpr hp]
  have he : s =ᶠ[𝓝 x] fun _ ↦ (0 : V) := by
    filter_upwards [hs] with y hy
    simpa [filtration,show ¬ p ≤ 0 by omega,show p ≠ 1 by omega] using hy
  rw [he.fderiv_eq]
  simp

theorem sections {l : ℂ → ℍ} {x : ℂ} (h : AnalyticAt ℂ (fun y ↦ (l y : ℂ)) x) :
    HasSectionsAt (filtration l) x := by
  intro p v hv
  by_cases i : p ≤ 0
  · exact ⟨fun _ ↦ v,analyticAt_const,Eventually.of_forall (by simp [filtration,i]),rfl⟩
  by_cases j : p = 1
  · subst p
    simp only [filtration,i,ite_false,ite_true,line,Submodule.mem_span_singleton] at hv
    obtain ⟨c,rfl⟩ := hv
    refine ⟨fun y ↦ c • vector (l y),?_,Eventually.of_forall (fun y ↦ ?_),rfl⟩
    · have hc : AnalyticAt ℂ (fun _ : ℂ ↦ c) x := analyticAt_const
      have ho : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) x := analyticAt_const
      exact hc.smul (h.prod ho)
    · simp [filtration,line,Submodule.mem_span_singleton]
  · simp [filtration,i,j] at hv
    subst v
    exact ⟨fun _ ↦ 0,analyticAt_const,Eventually.of_forall (by simp),rfl⟩

end Q478.Twelve.WeightOne
