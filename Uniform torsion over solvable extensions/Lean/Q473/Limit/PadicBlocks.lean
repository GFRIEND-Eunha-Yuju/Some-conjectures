import Q473.Limit.PadicReduction

/-! The same finite quotients can be used after taking an arbitrary
number of copies of the original integral representation. -/

namespace Q473.Limit

variable (p : ℕ) [Fact p.Prime] (N : Type*) [Fintype N]

/-- Coordinate projection to a single copy of the lattice. -/
noncomputable def padicBlock {r : ℕ} (x : ↥(padicLattice p (Fin r × N))) (i : Fin r) :
    ↥(padicLattice p N) :=
  ⟨fun a => x.val (i, a), (mem_padicLattice_iff p N _).mpr fun a =>
    (mem_padicLattice_iff p (Fin r × N) x.val).mp x.property (i, a)⟩

/-- The diagonal action on the enlarged lattice. -/
noncomputable def padicBlockAction (G : Type*) [SMul G ↥(padicLattice p N)] (r : ℕ) :
    SMul G ↥(padicLattice p (Fin r × N)) where
  smul g x :=
    ⟨fun j => (g • padicBlock p N x j.1 : ↥(padicLattice p N)).val j.2,
      (mem_padicLattice_iff p (Fin r × N) _).mpr fun j =>
        (mem_padicLattice_iff p N _).mp
          (g • padicBlock p N x j.1 : ↥(padicLattice p N)).property j.2⟩

/-- The original finite group at level k acts on all copies at that level. -/
def residueBlockAction (D : ℕ → Type*) [∀ k, SMul (D k) (N → ZMod (p ^ k))]
    (r k : ℕ) : SMul (D k) (Fin r × N → ZMod (p ^ k)) where
  smul g x j := (g • (fun a : N => x (j.1, a)) : N → ZMod (p ^ k)) j.2

variable {G : Type*} [SMul G ↥(padicLattice p N)]

theorem padicBlockAction_eqv [Group G] {D : ℕ → Type*} [∀ k, Group (D k)]
    [∀ k, SMul (D k) (N → ZMod (p ^ k))]
    (ρ : ∀ k, G →* D k)
    (heqv : ∀ k g x, padicReduction p N k (g • x) = ρ k g • padicReduction p N k x)
    (r : ℕ) :
    letI := padicBlockAction p N G r
    letI := residueBlockAction p N D r
    ∀ k g x, padicReduction p (Fin r × N) k (g • x) =
      ρ k g • padicReduction p (Fin r × N) k x :=
  fun k g x => funext fun j => congrFun (heqv k g (padicBlock p N x j.1)) j.2

theorem padicBlockAction_apply (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b)
    (r : ℕ) :
    letI := padicBlockAction p N G r
    ∀ (g : G) (x : ↥(padicLattice p (Fin r × N))) (i : Fin r) (a : N),
      (g • x : ↥(padicLattice p (Fin r × N))).val (i, a) = ∑ b, M g a b * x.val (i, b) :=
  fun g x i a => hact g (padicBlock p N x i) a

end Q473.Limit
