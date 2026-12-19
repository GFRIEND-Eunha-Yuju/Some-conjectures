import CechTransport

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} (d : Datum D a)

/-- Local arrows into the chosen atlas object, compatible on all overlaps. -/
structure Frame (b : T ⟶ S) where
  val : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A), g ≫ b = x ≫ a → (V ⟶ D.R)
  target : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a),
    val g x h ≫ D.t = x ≫ d.obj
  natural : ∀ {V W : Scheme.{u}} (k : W ⟶ V) (g : V ⟶ T) (x : V ⟶ A)
    (h : g ≫ b = x ≫ a), k ≫ val g x h = val (k ≫ g) (k ≫ x) (by simp [h])
  changeLift : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x y : V ⟶ A)
    (h : g ≫ b = x ≫ a) (j : g ≫ b = y ≫ a),
    D.join (val g x h) (d.transport x y (h.symm.trans j))
      (by rw [target, d.transport_s]) = val g y j

variable {d} {b : T ⟶ S}

@[ext] theorem Frame.ext {F G : d.Frame b}
    (he : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a),
      F.val g x h = G.val g x h) : F = G := by
  cases F
  cases G
  congr 1
  funext V g x h
  exact he g x h

variable [GroupoidLaws D] (d) (z : T ⟶ A)

omit [GroupoidLaws D] in
theorem join_congr {V : Scheme.{u}} {r s r' s' : V ⟶ D.R}
    {h : r ≫ D.t = s ≫ D.s} {h' : r' ≫ D.t = s' ≫ D.s}
    (er : r = r') (es : s = s') : D.join r s h = D.join r' s' h' := by
  subst r'
  subst s'
  rfl

def frameOfArrow (r : T ⟶ D.R) (hr : r ≫ D.t = z ≫ d.obj) :
    d.Frame (z ≫ a) where
  val g x h := D.join (g ≫ r) (d.transport (g ≫ z) x (by rw [Category.assoc, h]))
    (by rw [Category.assoc, hr, d.transport_s, Category.assoc])
  target g x h := by rw [Atlas.join_t, d.transport_t]
  natural k g x h := by
    rw [D.pre_join]
    apply join_congr (D := D)
    · exact (Category.assoc k g r).symm
    · rw [d.pre_transport]
      congr 1

  changeLift g x y h j := by
    rw [GroupoidLaws.assoc]
    congr 1
    exact d.transport_comp _ _ _ _ _

def localTrivialization :
    d.Frame (z ≫ a) ≃ {r : T ⟶ D.R // r ≫ D.t = z ≫ d.obj} where
  toFun F := ⟨F.val (𝟙 T) z (Category.id_comp _), F.target _ _ _⟩
  invFun r := d.frameOfArrow z r.1 r.2
  left_inv F := by
    apply Frame.ext
    intro V g x h
    have hn := F.natural g (𝟙 T) z (Category.id_comp _)
    simp only [Category.comp_id] at hn
    refine Eq.trans ?_ (F.changeLift g (g ≫ z) x (Category.assoc _ _ _).symm h)
    dsimp only [frameOfArrow]
    congr 1 <;> exact hn
  right_inv r := by
    apply Subtype.ext
    dsimp only [frameOfArrow]
    refine Eq.trans ?_ (GroupoidLaws.right (D := D) r.val)
    apply join_congr (D := D)
    · exact Category.id_comp r.val
    · simp only [Category.id_comp, d.transport_refl]
      rw [← Category.assoc r.val D.t D.unit, r.property, Category.assoc]

end
end Bridge434.Cech.Datum




