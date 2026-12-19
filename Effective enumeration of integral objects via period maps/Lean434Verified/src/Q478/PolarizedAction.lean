import Q478.WeightOne

/-!
# Polarized change of marking for the upper half-plane

The arithmetic group is the image of the integral special linear group
inside the real general linear group.  Its action on the complexified
plane is real with respect to coordinatewise conjugation.
-/
open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
namespace Q478.Twelve.WeightOne
set_option maxHeartbeats 1200000

/-- Complexification of the underlying real action on the marked plane. -/
def act (g : 𝒮ℒ) : V →ₗ[ℂ] V where
  toFun v := ((g.val.val 0 0 : ℂ) * v.1 + (g.val.val 0 1 : ℂ) * v.2,
    (g.val.val 1 0 : ℂ) * v.1 + (g.val.val 1 1 : ℂ) * v.2)
  map_add' := by intro x y; ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' := by intro c v; apply Prod.ext <;> simp <;> ring

theorem act_bar (g : 𝒮ℒ) (v : V) : act g (bar v) = bar (act g v) := by
  simp [act,bar]

@[simp] theorem act_one (v : V) : act 1 v = v := by
  apply Prod.ext <;> simp [act]

theorem act_mul (g h : 𝒮ℒ) (v : V) : act (g * h) v = act g (act h v) := by
  apply Prod.ext <;> simp [act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A group representation on the complexification, with explicit inverse. -/
def representation : 𝒮ℒ →* (V ≃ₗ[ℂ] V) where
  toFun g := LinearEquiv.ofLinearMap (act g) (act g⁻¹)
    (by apply LinearMap.ext; intro v; simp [← act_mul]) (by apply LinearMap.ext; intro v; simp [← act_mul])
  map_one' := by apply LinearEquiv.ext; intro v; exact act_one v
  map_mul' g h := by apply LinearEquiv.ext; intro v; exact act_mul g h v

theorem det_eq (g : 𝒮ℒ) : g.val.val.det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Subgroup.HasDetOne.det_eq g.property]
  rfl

theorem isometry (g : 𝒮ℒ) (v w : V) : form (act g v) (act g w) = form v w := by
  have hg := congrArg Complex.ofReal (det_eq g)
  simp only [Matrix.det_fin_two,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one] at hg
  simp only [act, form, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination (v.2 * w.1 - v.1 * w.2) * hg

theorem act_vector (g : 𝒮ℒ) (z : ℍ) :
    act g (vector z) = denom g.val z • vector (g • z) := by
  have hp : 0 < g.val.val.det := by rw [det_eq]; exact one_pos
  have he : ((g • z : ℍ) : ℂ) = num g.val z / denom g.val z := coe_smul_of_det_pos hp z
  apply Prod.ext
  · change _ + _ * (1 : ℂ) = denom g.val z * ((g • z : ℍ) : ℂ)
    rw [he,mul_div_cancel₀ _ (denom_ne_zero _ _),mul_one]
    rfl
  · change _ + _ * (1 : ℂ) = denom g.val z * 1
    rw [mul_one,mul_one]; rfl

theorem act_line (g : 𝒮ℒ) (z : ℍ) : (line z).map (act g) = line (g • z) := by
  rw [line,Submodule.map_span,Set.image_singleton,act_vector,line]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (denom_ne_zero g.val z)) _

#print axioms act_bar
#print axioms representation
#print axioms isometry
#print axioms act_line
end Q478.Twelve.WeightOne
