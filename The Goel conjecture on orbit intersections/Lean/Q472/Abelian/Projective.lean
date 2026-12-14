import Q472.Abelian.Equations
import Q472.Abelian.Formula

/-!
Projective division. The extra variable is the inverse of the product of
the branch guard with the selected output coordinate.
-/
namespace Q472.Abelian.Projective

variable {R S L G : Type*} [CommRing R] [CommRing S] [Field L]
  [AddCommGroup G] {d s : ℕ}

structure Data (R S : Type*) [CommRing R] [CommRing S] (d s : ℕ) where
  incl : R →+* S
  X : Fin d → R
  z : S
  F : Fin s → R
  O : Fin d → R
  sub : (Fin d → R) → (Fin d → R) → List (R × (Fin d → R))
  Y : Fin d → R
  j : Fin d

variable (D : Data R S d s)

def branches (m : ℕ) := Formula.multiples D.sub D.O D.X m

def system (i : Fin d) (b : R × (Fin d → R)) :=
  Equations.system (D.incl ∘ D.F) (D.incl ∘ D.X) D.z i D.j (D.incl ∘ D.Y)
    (D.incl b.1, D.incl ∘ b.2)

structure Model (D : Data R S d s) (L G : Type*) [Field L] [AddCommGroup G] where
  ev : (Fin d → L) → R →+* L
  evAux : (Fin (d+1) → L) → S →+* L
  restrict : ∀ v r, evAux v (D.incl r) = ev (Fin.tail v) r
  aux : ∀ v, evAux v D.z = v 0
  coord : ∀ w i, ev w (D.X i) = w i
  rep : (Fin d → L) → G → Prop
  target : G
  target_rep : ∀ w, rep (ev w ∘ D.Y) target
  target_nonzero : ∀ w, ev w (D.Y D.j) ≠ 0
  zero_rep : ∀ w, rep (ev w ∘ D.O) 0
  projective : ∀ {u v x y}, rep u x → rep v y →
    (x = y ↔ ∃ c : L, c ≠ 0 ∧ ∀ a, u a = c * v a)
  equations : ∀ (w : Fin d → L) i, w i = 1 →
    ((∀ a, ev w (D.F a) = 0) ↔ ∃ x, rep w x)
  cover : ∀ x, ∃ (i : Fin d) (w : Fin d → L), w i = 1 ∧ rep w x
  sub : ∀ w, Formula.SubCorrect (ev w) rep D.sub

variable {D} (M : Model D L G)

theorem system_iff (i : Fin d) (b : R × (Fin d → R)) (v : Fin (d+1) → L) :
    (∀ a, M.evAux v (system D i b a) = 0) ↔
    (∀ a, M.ev (Fin.tail v) (D.F a) = 0) ∧ (Fin.tail v) i = 1 ∧
    M.ev (Fin.tail v) b.1 ≠ 0 ∧
    v 0 = (M.ev (Fin.tail v) b.1 * M.ev (Fin.tail v) (b.2 D.j))⁻¹ ∧
    (∃ c : L, c ≠ 0 ∧ ∀ a, M.ev (Fin.tail v) (b.2 a) =
      c * M.ev (Fin.tail v) (D.Y a)) := by
  have hn : M.evAux v ((D.incl ∘ D.Y) D.j) ≠ 0 := by
    simpa only [Function.comp_apply, M.restrict] using M.target_nonzero (Fin.tail v)
  have he := Equations.system_zero_iff (D.incl ∘ D.F) (D.incl ∘ D.X) D.z
    i D.j (D.incl ∘ D.Y) (D.incl b.1, D.incl ∘ b.2) (M.evAux v) hn
  have hp := Equations.projective_iff D.j (D.incl ∘ D.Y)
    (D.incl b.1, D.incl ∘ b.2) (M.evAux v) hn
  simp only [Function.comp_apply, M.restrict, M.aux, M.coord] at he hp
  refine he.trans ?_
  rw [← hp]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_left_comm

theorem branch_correct {w : Fin d → L} {x : G} (hx : M.rep w x) (m : ℕ) :
    Formula.Correct (M.ev w) M.rep (branches D m) (m • x) := by
  have hc : M.ev w ∘ D.X = w := funext (M.coord w)
  exact Formula.multiples_correct (M.sub w) (M.zero_rep w)
    (X := D.X) (by rwa [hc]) m

theorem solution_iff (m : ℕ) (i : Fin d) (b : R × (Fin d → R))
    (hb : b ∈ branches D m) (v : Fin (d+1) → L) :
    (∀ a, M.evAux v (system D i b a) = 0) ↔
    (Fin.tail v) i = 1 ∧
    M.ev (Fin.tail v) b.1 ≠ 0 ∧
    v 0 = (M.ev (Fin.tail v) b.1 * M.ev (Fin.tail v) (b.2 D.j))⁻¹ ∧
    ∃ x, M.rep (Fin.tail v) x ∧ m • x = M.target := by
  rw [system_iff M]
  constructor
  · rintro ⟨hF, hi, hg, hz, hscale⟩
    obtain ⟨x, hx⟩ := (M.equations _ i hi).mp hF
    exact ⟨hi, hg, hz, x, hx, (M.projective ((branch_correct M hx m).2 b hb hg)
      (M.target_rep (Fin.tail v))).mpr hscale⟩
  · rintro ⟨hi, hg, hz, x, hx, hxt⟩
    exact ⟨(M.equations _ i hi).mpr ⟨x, hx⟩, hi, hg, hz,
      (M.projective ((branch_correct M hx m).2 b hb hg) (M.target_rep (Fin.tail v))).mp hxt⟩

theorem normalized_unique {u v : Fin d → L} {x : G} (i : Fin d)
    (hu : u i = 1) (hv : v i = 1) (hx : M.rep u x) (hy : M.rep v x) : u = v := by
  obtain ⟨c, _, hc⟩ := (M.projective hx hy).mp rfl
  have h1 : c = 1 := by simpa only [hu, hv, mul_one] using (hc i).symm
  funext a
  simpa only [h1, one_mul] using hc a

theorem finite_system (m : ℕ) (i : Fin d) (b : R × (Fin d → R))
    (hb : b ∈ branches D m) (finite : {x : G | m • x = M.target}.Finite) :
    {v : Fin (d+1) → L | ∀ a, M.evAux v (system D i b a) = 0}.Finite := by
  let pieces := fun x : G => {v : Fin (d+1) → L |
    (Fin.tail v) i = 1 ∧ M.rep (Fin.tail v) x ∧
    v 0 = (M.ev (Fin.tail v) b.1 * M.ev (Fin.tail v) (b.2 D.j))⁻¹}
  have each : ∀ x, (pieces x).Finite := by
    intro x
    apply Set.Subsingleton.finite
    intro u hu v hv
    have ht : Fin.tail u = Fin.tail v := normalized_unique M i hu.1 hv.1 hu.2.1 hv.2.1
    funext a
    cases a using Fin.cases with
    | zero => rw [hu.2.2, hv.2.2, ht]
    | succ j => exact congrFun ht j
  refine (finite.biUnion (fun x _ => each x)).subset ?_
  intro v hv
  obtain ⟨hi, _, hz, x, hx, ht⟩ := (solution_iff M m i b hb v).mp hv
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨ht, hi, hx, hz⟩⟩

theorem covered (m : ℕ) (x : G) :
    (∃ (i : Fin d) (b : R × (Fin d → R)), b ∈ branches D m ∧
      ∃ v : Fin (d+1) → L, (∀ a, M.evAux v (system D i b a) = 0) ∧ M.rep (Fin.tail v) x) ↔
      m • x = M.target := by
  constructor
  · rintro ⟨i, b, hb, v, hv, hx⟩
    obtain ⟨_, _, _, y, hy, ht⟩ := (solution_iff M m i b hb v).mp hv
    have hxy := (M.projective hx hy).mpr ⟨1, one_ne_zero, fun a => (one_mul _).symm⟩
    rwa [hxy]
  · intro ht
    obtain ⟨i, w, hi, hx⟩ := M.cover x
    obtain ⟨b, hb, hg⟩ := (branch_correct M hx m).1
    let v : Fin (d+1) → L := Fin.cons ((M.ev w b.1 * M.ev w (b.2 D.j))⁻¹) w
    have htail : Fin.tail v = w := by funext j; simp [v, Fin.tail]
    refine ⟨i, b, hb, v, (solution_iff M m i b hb v).mpr ?_, by rwa [htail]⟩
    rw [htail]
    exact ⟨hi, hg, by simp [v], x, hx, ht⟩

end Q472.Abelian.Projective
