import Q476.AlgoConstructible

/-! The graph of translation by a fixed point on a Weierstrass curve.
For a finite offset the four branches are the origin, the opposite point,
the double and the secant. Only the secant needs a variable denominator. -/

namespace Q476.CurveEllipticGraph

open Q476.Algo WeierstrassCurve

variable {L : Type*} [Field L] {W : WeierstrassCurve L}

def point : W.toAffine.Point → Fin 3 → L
  | .zero => ![0, 0, 0]
  | .some x y _ => ![1, x, y]

theorem point_injective : Function.Injective (point (W := W)) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hy => exact (zero_ne_one (show (0 : L) = 1 from congrFun h 0)).elim
  | some x y hx =>
    cases Q with
    | zero => exact (one_ne_zero (show (1 : L) = 0 from congrFun h 0)).elim
    | some a b ha =>
      rw [Affine.Point.some.injEq]
      exact ⟨congrFun h 1, congrFun h 2⟩

private abbrev Coordinates := Fin 3 ⊕ Fin 3

private def diff (p q : PolyExpr Coordinates L) : PolyExpr Coordinates L :=
  .add p (.mul (.const (-1)) q)

private theorem value_diff (p q : PolyExpr Coordinates L) (z : Coordinates → L) :
    (diff p q).value z = p.value z - q.value z := by
  simp [diff, PolyExpr.value, sub_eq_add_neg]

private def same (p q : PolyExpr Coordinates L) : DNF Coordinates L :=
  [⟨[diff p q], []⟩]

private theorem holds_same (p q : PolyExpr Coordinates L) (z : Coordinates → L) :
    DNF.Holds (same p q) z ↔ p.value z = q.value z := by
  simp [same, DNF.Holds, Clause.Holds, value_diff, sub_eq_zero]

private def tupleTest (f : Fin 3 → Coordinates) (v : Fin 3 → PolyExpr Coordinates L) :
    DNF Coordinates L :=
  [⟨(List.finRange 3).map (fun i => diff (.var (f i)) (v i)), []⟩]

private theorem holds_tupleTest (f : Fin 3 → Coordinates) (v : Fin 3 → PolyExpr Coordinates L)
    (z : Coordinates → L) :
    DNF.Holds (tupleTest f v) z ↔ (fun i => z (f i)) = (fun i => (v i).value z) := by
  simp [tupleTest, DNF.Holds, Clause.Holds, value_diff, PolyExpr.value, sub_eq_zero, funext_iff]

private def output (v : Fin 3 → L) : DNF Coordinates L :=
  tupleTest Sum.inr (fun i => .const (v i))

private theorem holds_output (v u y : Fin 3 → L) :
    DNF.Holds (output v) (Sum.elim u y) ↔ y = v :=
  holds_tupleTest Sum.inr (fun i => .const (v i)) (Sum.elim u y)

private def finiteSource (W : WeierstrassCurve L) : DNF Coordinates L :=
  let x : PolyExpr Coordinates L := .var (.inl 1)
  let y : PolyExpr Coordinates L := .var (.inl 2)
  DNF.inter (same (.var (.inl 0)) (.const 1))
    (same (.add (.add (.pow y 2) (.mul (.mul (.const W.a₁) x) y)) (.mul (.const W.a₃) y))
      (.add (.add (.add (.pow x 3) (.mul (.const W.a₂) (.pow x 2))) (.mul (.const W.a₄) x))
        (.const W.a₆)))

private theorem holds_finiteSource (W : WeierstrassCurve L) (u v : Fin 3 → L) :
    DNF.Holds (finiteSource W) (Sum.elim u v) ↔ u 0 = 1 ∧ W.toAffine.Equation (u 1) (u 2) := by
  rw [finiteSource, DNF.holds_inter, holds_same, holds_same, Affine.equation_iff]
  rfl

/-- Both equations use the output abscissa directly. Their degrees are at most three and two. -/
private def secant (W : WeierstrassCurve L) (a b : L) : DNF Coordinates L :=
  let x : PolyExpr Coordinates L := .var (.inl 1)
  let y : PolyExpr Coordinates L := .var (.inl 2)
  let X : PolyExpr Coordinates L := .var (.inr 1)
  let den := diff x (.const a)
  let num := diff y (.const b)
  DNF.inter (same (.var (.inr 0)) (.const 1))
    (DNF.inter
      (same (.mul X (.pow den 2))
        (diff (.add (.pow num 2) (.mul (.mul (.const W.a₁) num) den))
          (.mul (.add (.add (.const W.a₂) x) (.const a)) (.pow den 2))))
      (same (.mul (.var (.inr 2)) den)
        (diff (.mul num (diff x X))
          (.mul (.add (.add y (.mul (.const W.a₁) X)) (.const W.a₃)) den))))

private theorem clearX (W : WeierstrassCurve L) (x y a b : L) (hx : x ≠ a) :
    W.toAffine.addX x a ((y - b) / (x - a)) * (x - a) ^ 2 =
      (y - b) ^ 2 + W.a₁ * (y - b) * (x - a) - (W.a₂ + x + a) * (x - a) ^ 2 := by
  have hd := sub_ne_zero.mpr hx
  unfold Affine.addX
  field_simp [hd]
  ring

private theorem clearY (W : WeierstrassCurve L) (x y a b : L) (hx : x ≠ a) :
    W.toAffine.addY x a y ((y - b) / (x - a)) * (x - a) =
      (y - b) * (x - W.toAffine.addX x a ((y - b) / (x - a))) -
      (y + W.a₁ * W.toAffine.addX x a ((y - b) / (x - a)) + W.a₃) * (x - a) := by
  have hd := sub_ne_zero.mpr hx
  have algebraic (u : L) :
      (-((y - b) / (x - a) * (u - x) + y) - W.a₁ * u - W.a₃) * (x - a) =
        (y - b) * (x - u) - (y + W.a₁ * u + W.a₃) * (x - a) := by
    field_simp [hd]
    ring
  exact algebraic (W.toAffine.addX x a ((y - b) / (x - a)))

private theorem holds_secant (W : WeierstrassCurve L) (x y a b : L) (hx : x ≠ a)
    (v : Fin 3 → L) :
    DNF.Holds (secant W a b) (Sum.elim ![1, x, y] v) ↔
      v = ![1, W.toAffine.addX x a ((y - b) / (x - a)),
        W.toAffine.addY x a y ((y - b) / (x - a))] := by
  simp only [secant, DNF.holds_inter, holds_same, value_diff, PolyExpr.value,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    have hd := sub_ne_zero.mpr hx
    have abscissa := mul_right_cancel₀ (pow_ne_zero 2 hd) (h₁.trans (clearX W x y a b hx).symm)
    rw [abscissa] at h₂
    have ordinate := mul_right_cancel₀ hd (h₂.trans (clearY W x y a b hx).symm)
    funext i
    fin_cases i
    · exact h₀
    · exact abscissa
    · exact ordinate
  · rintro rfl
    exact ⟨rfl, clearX W x y a b hx, clearY W x y a b hx⟩

private def branch (i : Fin 3) (a : L) (yes no : DNF Coordinates L) : DNF Coordinates L :=
  let test := same (.var (.inl i)) (.const a)
  DNF.inter test yes ++ DNF.inter (DNF.compl test) no

variable [DecidableEq L]

private theorem holds_branch (i : Fin 3) (a : L) (yes no : DNF Coordinates L)
    (u v : Fin 3 → L) :
    DNF.Holds (branch i a yes no) (Sum.elim u v) ↔
      if u i = a then DNF.Holds yes (Sum.elim u v) else DNF.Holds no (Sum.elim u v) := by
  simp only [branch, DNF.holds_append, DNF.holds_inter, DNF.holds_compl, holds_same,
    PolyExpr.value, Sum.elim_inl]
  by_cases h : u i = a <;> simp [h]

private def finiteGraph : W.toAffine.Point → DNF Coordinates L
  | .zero => tupleTest Sum.inr (fun i => .var (.inl i))
  | .some a b h =>
    branch 1 a
      (branch 2 (W.toAffine.negY a b) (output ![0, 0, 0])
        (output (point (W := W) (Affine.Point.some a b h + Affine.Point.some a b h))))
      (secant W a b)

private theorem holds_finiteGraph (T : W.toAffine.Point) (x y : L)
    (h : W.toAffine.Nonsingular x y) (v : Fin 3 → L) :
    DNF.Holds (finiteGraph T) (Sum.elim ![1, x, y] v) ↔
      v = point (Affine.Point.some x y h + T) := by
  cases T with
  | zero =>
    rw [finiteGraph, holds_tupleTest]
    rfl
  | some a b ht =>
    rw [finiteGraph, holds_branch, show (![1, x, y] : Fin 3 → L) 1 = x from rfl]
    by_cases hx : x = a
    · rw [ite_eq_left hx, holds_branch, show (![1, x, y] : Fin 3 → L) 2 = y from rfl]
      by_cases hy : y = W.toAffine.negY a b
      · rw [ite_eq_left hy, holds_output, Affine.Point.add_of_Y_eq hx hy]
        rfl
      · rw [ite_eq_right hy, holds_output]
        have eq := Affine.Y_eq_of_Y_ne h.left ht.left hx hy
        subst x
        subst y
        rfl
    · have nonvertical : ¬ (x = a ∧ y = W.toAffine.negY a b) := fun hn => hx hn.1
      rw [ite_eq_right hx, Affine.Point.add_some nonvertical, point, Affine.slope_of_X_ne hx]
      exact holds_secant W x y a b hx v

def graph (T : W.toAffine.Point) : DNF (Fin 3 ⊕ Fin 3) L :=
  DNF.inter (tupleTest Sum.inl (fun i => .const ((point (0 : W.toAffine.Point)) i)))
      (output (point T)) ++
    DNF.inter (finiteSource W) (finiteGraph T)

private theorem graph_cases (T : W.toAffine.Point) (u v : Fin 3 → L) :
    DNF.Holds (graph T) (Sum.elim u v) ↔
      (u = point (0 : W.toAffine.Point) ∧ v = point T) ∨
      (u 0 = 1 ∧ W.toAffine.Equation (u 1) (u 2)) ∧ DNF.Holds (finiteGraph T) (Sum.elim u v) := by
  rw [graph, DNF.holds_append, DNF.holds_inter, DNF.holds_inter, holds_tupleTest,
    holds_output, holds_finiteSource]
  rfl

theorem holds_graph (T P : W.toAffine.Point) (y : Fin 3 → L) :
    DNF.Holds (graph T) (Sum.elim (point P) y) ↔ y = point (P + T) := by
  rw [graph_cases]
  cases P with
  | zero =>
    constructor
    · rintro (⟨_, hv⟩ | ⟨⟨h, _⟩, _⟩)
      · exact hv
      · exact (zero_ne_one (show (0 : L) = 1 from h)).elim
    · exact fun h => Or.inl ⟨rfl, h⟩
  | some a b h =>
    constructor
    · rintro (⟨he, _⟩ | ⟨_, hv⟩)
      · exact (one_ne_zero (show (1 : L) = 0 from congrFun he 0)).elim
      · exact (holds_finiteGraph T a b h y).mp hv
    · exact fun hy => Or.inr ⟨⟨rfl, h.left⟩, (holds_finiteGraph T a b h y).mpr hy⟩

/-- The input guard rules out all triples outside the image of the point encoding. -/
theorem graph_exact [W.IsElliptic] (T : W.toAffine.Point) (u v : Fin 3 → L) :
    DNF.Holds (graph T) (Sum.elim u v) ↔
      ∃ P : W.toAffine.Point, u = point P ∧ v = point (P + T) := by
  constructor
  · intro h
    have source : ∃ P : W.toAffine.Point, u = point P := by
      rcases (graph_cases T u v).mp h with ⟨hu, _⟩ | ⟨⟨hu, he⟩, _⟩
      · exact ⟨0, hu⟩
      · refine ⟨.some (u 1) (u 2) (Affine.equation_iff_nonsingular.mp he), ?_⟩
        funext i
        fin_cases i
        · exact hu
        · rfl
        · rfl
    obtain ⟨P, rfl⟩ := source
    exact ⟨P, rfl, (holds_graph T P v).mp h⟩
  · rintro ⟨P, rfl, hv⟩
    exact (holds_graph T P v).mpr hv

end Q476.CurveEllipticGraph
