import WholeCoverSaturation
import WholeDisjoint
import PositiveActionPullback

/-! # Gluing the atlas action on complementary components (§4.2)

The two open summands also decompose the arrow space after base change.
A test scheme need not lie in one summand: we split the test itself to
verify composition, and to descend equivariance of a map out of the union.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole.AtlasAction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
variable {S B X Y Z P Q T : Scheme.{0}} {D : Atlas S}

private theorem splitColimit {i : X ⟶ Z} {j : Y ⟶ Z} [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : IsCompl (Set.range i) (Set.range j)) {x : P ⟶ Z}
    {U V : Scheme.{0}} {k : U ⟶ P} {l : V ⟶ P} {u : U ⟶ X} {v : V ⟶ Y}
    (hk : IsPullback k u x i) (hl : IsPullback l v x j) :
    Nonempty (IsColimit (BinaryCofan.mk k l)) := by
  have : IsOpenImmersion k := IsOpenImmersion.of_isPullback hk.flip inferInstance
  have : IsOpenImmersion l := IsOpenImmersion.of_isPullback hl.flip inferInstance
  apply nonempty_isColimit_binaryCofanMk_of_isCompl
  have h : IsCompl (Set.range k) (Set.range l) := by
    rw [range_fst_of_isPullback hk, range_fst_of_isPullback hl]
    exact hc.preimage x
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj,
    TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top,
    TopologicalSpace.Opens.coe_bot, Scheme.Hom.coe_opensRange] at h ⊢
  exact h

private theorem splitExt {i : X ⟶ Z} {j : Y ⟶ Z} [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : IsCompl (Set.range i) (Set.range j)) (x : P ⟶ Z) {f g : P ⟶ T}
    (hi : ∀ {Q : Scheme.{0}} (u : Q ⟶ P) (b : Q ⟶ X), u ≫ x = b ≫ i → u ≫ f = u ≫ g)
    (hj : ∀ {Q : Scheme.{0}} (u : Q ⟶ P) (b : Q ⟶ Y), u ≫ x = b ≫ j → u ≫ f = u ≫ g) :
    f = g := by
  obtain ⟨c⟩ := splitColimit hc (IsPullback.of_hasPullback x i) (IsPullback.of_hasPullback x j)
  exact BinaryCofan.IsColimit.hom_ext c (hi _ _ pullback.condition) (hj _ _ pullback.condition)

variable {a : Z ⟶ D.U} {π : Z ⟶ B} {b : X ⟶ D.U} {ρ : X ⟶ B}
  {c : Y ⟶ D.U} {σ : Y ⟶ B} {i : X ⟶ Z} {j : Y ⟶ Z}
  {m : pullback D.t a ⟶ Z} {r s : P ⟶ D.R} {x y z : P ⟶ Z}

private theorem rawPre (h : Carries m r x y) (u : Q ⟶ P) :
    Carries m (u ≫ r) (u ≫ x) (u ≫ y) := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨by simp only [Category.assoc,e], ?_⟩
  rw [← Category.assoc u (pullback.lift r x e) m]
  congr 1
  apply pullback.hom_ext <;> simp

private theorem rawUnique (h : Carries m r x y) (k : Carries m r x z) : y = z := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  rfl

private theorem rawMap (A : AtlasAction D b ρ) (hi : i ≫ a = b)
    (hm : actionPullbackMap D.t a i hi ≫ m = A.act ≫ i) {v w : P ⟶ X}
    (h : Carries A.act r v w) : Carries m r (v ≫ i) (w ≫ i) := by
  obtain ⟨e,rfl⟩ := h
  have e' : r ≫ D.t = (v ≫ i) ≫ a := by rw [Category.assoc,hi,e]
  refine ⟨e',?_⟩
  have eq : pullback.lift r (v ≫ i) e' = pullback.lift r v e ≫ actionPullbackMap D.t a i hi := by
    apply pullback.hom_ext <;> simp [actionPullbackMap_fst,actionPullbackMap_snd]
  rw [eq,Category.assoc,hm,Category.assoc]

private theorem rawLift (A : AtlasAction D b ρ) (hi : i ≫ a = b)
    (hm : actionPullbackMap D.t a i hi ≫ m = A.act ≫ i) (h : Carries m r x y)
    (v : P ⟶ X) (hv : x = v ≫ i) : ∃ w : P ⟶ X, Carries A.act r v w ∧ y = w ≫ i := by
  subst x
  have e : r ≫ D.t = v ≫ b := by rw [h.choose,Category.assoc,hi]
  have k : Carries A.act r v (pullback.lift r v e ≫ A.act) := ⟨e,rfl⟩
  exact ⟨_,k,rawUnique h (rawMap A hi hm k)⟩

private theorem unitOn (A : AtlasAction D b ρ) (hi : i ≫ a = b)
    (hm : actionPullbackMap D.t a i hi ≫ m = A.act ≫ i) (h : Carries m (x ≫ a ≫ D.unit) x y)
    (u : Q ⟶ P) (v : Q ⟶ X) (hv : u ≫ x = v ≫ i) : u ≫ y = u ≫ x := by
  have hk := rawPre h u
  rw [← Category.assoc u x, hv,Category.assoc,← Category.assoc i a,hi] at hk
  rw [hv]
  exact rawUnique hk (rawMap A hi hm (A.unit v))

private theorem joinOn (A : AtlasAction D b ρ) (hi : i ≫ a = b)
    (hm : actionPullbackMap D.t a i hi ≫ m = A.act ≫ i) (e : r ≫ D.t = s ≫ D.s)
    (h : Carries m s x y) (k : Carries m r y z) {w : P ⟶ Z} (l : Carries m (D.join r s e) x w)
    (u : Q ⟶ P) (v : Q ⟶ X) (hv : u ≫ x = v ≫ i) : u ≫ w = u ≫ z := by
  obtain ⟨v',h',hv'⟩ := rawLift A hi hm (rawPre h u) v hv
  obtain ⟨v'',k',hv''⟩ := rawLift A hi hm (rawPre k u) v' hv'
  have l' := rawPre l u
  rw [D.pre_join,hv] at l'
  rw [hv'']
  exact rawUnique l' (rawMap A hi hm (A.cocycle (by simp only [Category.assoc,e]) h' k'))

/-- Gluing is independent of choices of parenthesization for the two anchor
and base maps. This is useful when the ambient anchor is `q ≫ a`. -/
theorem glue (A : AtlasAction D b ρ) (C : AtlasAction D c σ) (a : Z ⟶ D.U) (π : Z ⟶ B)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : IsCompl (Set.range i) (Set.range j)) (hi : i ≫ a = b) (hj : j ≫ a = c)
    (hi' : i ≫ π = ρ) (hj' : j ≫ π = σ) :
    ∃ E : AtlasAction D a π, A.Equivariant E i ∧ C.Equivariant E j := by
  obtain ⟨d⟩ := splitColimit hc (actionPullbackMap_square D.t a i hi)
    (actionPullbackMap_square D.t a j hj)
  let m := BinaryCofan.IsColimit.desc d (A.act ≫ i) (C.act ≫ j)
  have hmi : actionPullbackMap D.t a i hi ≫ m = A.act ≫ i :=
    BinaryCofan.IsColimit.inl_desc d _ _
  have hmj : actionPullbackMap D.t a j hj ≫ m = C.act ≫ j :=
    BinaryCofan.IsColimit.inr_desc d _ _
  refine ⟨⟨m,?_,?_,?_,?_⟩,fun h => rawMap A hi hmi h,fun h => rawMap C hj hmj h⟩
  · apply BinaryCofan.IsColimit.hom_ext d
    · rw [BinaryCofan.mk_inl,← Category.assoc,hmi,Category.assoc,hi,A.source,
        actionPullbackMap_fst_assoc]
    · rw [BinaryCofan.mk_inr,← Category.assoc,hmj,Category.assoc,hj,C.source,
        actionPullbackMap_fst_assoc]
  · apply BinaryCofan.IsColimit.hom_ext d
    · rw [BinaryCofan.mk_inl,← Category.assoc,hmi,Category.assoc,hi',A.over,
        actionPullbackMap_snd_assoc,hi']
    · rw [BinaryCofan.mk_inr,← Category.assoc,hmj,Category.assoc,hj',C.over,
        actionPullbackMap_snd_assoc,hj']
  · intro P x
    have e : (x ≫ a ≫ D.unit) ≫ D.t = x ≫ a := by simp
    let y := pullback.lift (x ≫ a ≫ D.unit) x e ≫ m
    have h : Carries m (x ≫ a ≫ D.unit) x y := ⟨e,rfl⟩
    exact ⟨e,splitExt hc x (unitOn A hi hmi h) (unitOn C hj hmj h)⟩
  · intro P r s x y z e h k
    have e' : D.join r s e ≫ D.t = x ≫ a := (D.join_t r s e).trans h.choose
    let w := pullback.lift (D.join r s e) x e' ≫ m
    have l : Carries m (D.join r s e) x w := ⟨e',rfl⟩
    exact ⟨e',splitExt hc x (joinOn A hi hmi e h k l) (joinOn C hj hmj e h k l)⟩

variable {d : T ⟶ D.U} {τ : T ⟶ B} {q : Z ⟶ T}
  {A : AtlasAction D b ρ} {C : AtlasAction D c σ} {E : AtlasAction D a π}
  {G : AtlasAction D d τ}

private theorem equivariantOn (hi : A.Equivariant E i) (hq : A.Equivariant G (i ≫ q))
    (h : Carries E.act r x y) {w : P ⟶ T} (l : Carries G.act r (x ≫ q) w)
    (u : Q ⟶ P) (v : Q ⟶ X) (hv : u ≫ x = v ≫ i) : u ≫ w = u ≫ y ≫ q := by
  have e : (u ≫ r) ≫ D.t = v ≫ b := by
    rw [Category.assoc,(E.ends h).1,← Category.assoc,hv,Category.assoc,hi.anchor]
  let v' := pullback.lift (u ≫ r) v e ≫ A.act
  have h' : Carries A.act (u ≫ r) v v' := ⟨e,rfl⟩
  have k := E.pre h u
  rw [hv] at k
  have hk := E.unique k (hi h')
  have l' := G.pre l u
  rw [← Category.assoc u x,hv,Category.assoc] at l'
  rw [← Category.assoc u y,hk,Category.assoc]
  exact G.unique l' (hq h')

/-- A map out of the glued action is equivariant if it is on each summand. -/
theorem equivariant_glue [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : IsCompl (Set.range i) (Set.range j)) (hi : A.Equivariant E i) (hj : C.Equivariant E j)
    (hq : q ≫ d = a) (hqi : A.Equivariant G (i ≫ q)) (hqj : C.Equivariant G (j ≫ q)) :
    E.Equivariant G q := by
  intro P r x y h
  have e : r ≫ D.t = (x ≫ q) ≫ d := by rw [Category.assoc,hq,(E.ends h).1]
  let w := pullback.lift r (x ≫ q) e ≫ G.act
  have l : Carries G.act r (x ≫ q) w := ⟨e,rfl⟩
  exact ⟨e,splitExt hc x (equivariantOn hi hqi h l) (equivariantOn hj hqj h l)⟩

/-- Coproduct in the category of atlas spaces over a fixed action. -/
theorem coprod_over {f : X ⟶ T} {g : Y ⟶ T} (hf : A.Equivariant G f) (hg : C.Equivariant G g)
    (hf' : f ≫ τ = ρ) (hg' : g ≫ τ = σ) :
    ∃ E : AtlasAction D (coprod.desc f g ≫ d) (coprod.desc f g ≫ τ),
      E.Equivariant G (coprod.desc f g) ∧ A.Equivariant E coprod.inl ∧
      C.Equivariant E coprod.inr := by
  obtain ⟨E,hi,hj⟩ := glue A C (coprod.desc f g ≫ d) (coprod.desc f g ≫ τ)
    coprod.inl coprod.inr (isCompl_range_inl_inr X Y)
    (by rw [coprod.inl_desc_assoc,hf.anchor]) (by rw [coprod.inr_desc_assoc,hg.anchor])
    (by rw [coprod.inl_desc_assoc,hf']) (by rw [coprod.inr_desc_assoc,hg'])
  refine ⟨E,equivariant_glue (isCompl_range_inl_inr X Y) hi hj rfl ?_ ?_,hi,hj⟩
  · rw [coprod.inl_desc]; exact hf
  · rw [coprod.inr_desc]; exact hg

#print axioms glue
#print axioms equivariant_glue
#print axioms coprod_over
end
end Positive.Whole.AtlasAction
