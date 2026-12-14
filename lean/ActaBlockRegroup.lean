module

public import ActaWilsAction

@[expose] public section

namespace ActaMixedShift

section
variable {P Q X Y : Type*}
variable (nx : P → X → X) (ny : Q → Y → Y)

theorem diffs_right_cross (p : P) (rs : List Q) (f : X × Y → ℝ)
    (x : X) (y : Y) :
    diffs ny rs (fun j => f (x,j) - f (nx p x,j)) y =
      diffs ny rs (fun j => f (x,j)) y -
      diffs ny rs (fun j => f (nx p x,j)) y := by
  induction rs generalizing y with
  | nil => rfl
  | cons q qs ih =>
    simp only [diffs, diff, shift, ih]
    ring1

/-- Commute two lists of differences by linearity in each block. -/
theorem diffs_commute (f : X × Y → ℝ) (ls : List P) (rs : List Q)
    (x : X) (y : Y) :
    diffs ny rs (fun j => diffs nx ls (fun i => f (i,j)) x) y =
      diffs nx ls (fun i => diffs ny rs (fun j => f (i,j)) y) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have h := diffs_right_cross nx ny p rs
      (fun z => diffs nx ps (fun i => f (i,z.2)) z.1) x y
    exact h.trans (congrArg₂ (fun a b : ℝ => a - b) (ih x) (ih (nx p x)))

variable [AddCommMonoid P] [AddCommMonoid Q]
variable (hx : ∀ x, nx 0 x = x) (hy : ∀ y, ny 0 y = y)
include hx hy

theorem diffs_blocks_project (f : X × Y → ℝ) (ls : List P) (rs : List Q)
    (x : X) (y : Y) :
    diffs (prodNext nx ny) (rs.map (fun q => (0,q)) ++ ls.map (fun p => (p,0)))
        f (x,y) =
      diffs ny rs (fun j => diffs nx ls (fun i => f (i,j)) x) y := by
  have base (i : X) (j : Y) :
      diffs (prodNext nx ny) (ls.map (fun p => (p,0))) f (i,j) =
        diffs nx ls (fun v => f (v,j)) i := by
    induction ls generalizing i with
    | nil => rfl
    | cons p ps ih =>
      have e : prodNext nx ny (p,0) (i,j) = (nx p i,j) := Prod.ext rfl (hy j)
      have d := congrArg (diffs (prodNext nx ny) (ps.map (fun p => (p,0))) f) e
      exact congrArg₂ (fun a b : ℝ => a - b) (ih i) (d.trans (ih (nx p i)))
  induction rs generalizing y with
  | nil => exact base x y
  | cons q qs ih =>
    have e : prodNext nx ny (0,q) (x,y) = (x,ny q y) := Prod.ext (hx x) rfl
    have d := congrArg (diffs (prodNext nx ny)
      (qs.map (fun q => (0,q)) ++ ls.map (fun p => (p,0))) f) e
    exact congrArg₂ (fun a b : ℝ => a - b) (ih y) (d.trans (ih (ny q y)))

theorem fd_blocks_iff
    (ax : ∀ p q x, nx p (nx q x) = nx (p+q) x)
    (ay : ∀ p q y, ny p (ny q y) = ny (p+q) y)
    (f : X × Y → ℝ) :
    FD (prodNext nx ny) f ↔
      ∀ ls rs x y, 0 ≤ diffs ny rs (fun j => diffs nx ls (fun i => f (i,j)) x) y := by
  constructor
  · intro h ls rs x y
    rw [← diffs_blocks_project nx ny hx hy f ls rs x y]
    exact h _ _
  · intro h
    have h0 (z : X × Y) : prodNext nx ny 0 z = z := by
      rcases z with ⟨x,y⟩
      exact Prod.ext (hx x) (hy y)
    have hadd (u v : P × Q) (z : X × Y) :
        prodNext nx ny u (prodNext nx ny v z) = prodNext nx ny (u+v) z :=
      Prod.ext (ax _ _ _) (ay _ _ _)
    refine dmc_of_pure_tests (prodNext nx ny) hadd h0 f ?_
    intro hs hp z
    rcases z with ⟨x,y⟩
    obtain ⟨ls,rs,e⟩ : ∃ ls rs, ∀ x y,
        diffs (prodNext nx ny) hs f (x,y) =
          diffs ny rs (fun j => diffs nx ls (fun i => f (i,j)) x) y := by
      induction hs with
      | nil => exact ⟨[], [], fun _ _ => rfl⟩
      | cons k ks ih =>
        obtain ⟨ls,rs,he⟩ := ih (fun j hj => hp j (List.mem_cons_of_mem k hj))
        rcases k with ⟨p,q⟩
        rcases hp (p,q) (List.mem_cons.mpr (Or.inl rfl)) with ep | eq
        · have ep' : p = 0 := ep
          subst p
          refine ⟨ls,q::rs,?_⟩
          intro i j
          have e₀ : prodNext nx ny (0,q) (i,j) = (i,ny q j) := Prod.ext (hx i) rfl
          have d := congrArg (diffs (prodNext nx ny) ks f) e₀
          exact congrArg₂ (fun a b : ℝ => a - b) (he i j) (d.trans (he i (ny q j)))
        · have eq' : q = 0 := eq
          subst q
          refine ⟨p::ls,rs,?_⟩
          intro i j
          have e₀ : prodNext nx ny (p,0) (i,j) = (nx p i,j) := Prod.ext rfl (hy j)
          have d := congrArg (diffs (prodNext nx ny) ks f) e₀
          have step := congrArg₂ (fun a b : ℝ => a - b) (he i j) (d.trans (he (nx p i) j))
          exact step.trans (diffs_right_cross nx ny p rs
            (fun z => diffs nx ls (fun v => f (v,z.2)) z.1) i j).symm
    rw [e]
    exact h ls rs x y

end

/-- The graph-independent translation theorem, now in full joint FD form. -/
theorem clique_translation_joint
    {P Q R X Y Z : Type*}
    [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R]
    (nx : P → X → X) (ny : Q → Y → Y) (nz : R → Z → Z)
    (hx : ∀ x, nx 0 x = x) (hy : ∀ y, ny 0 y = y) (hz : ∀ z, nz 0 z = z)
    (ax : ∀ p q x, nx p (nx q x) = nx (p+q) x)
    (ay : ∀ p q y, ny p (ny q y) = ny (p+q) y)
    (az : ∀ p q z, nz p (nz q z) = nz (p+q) z)
    (a : X → ℝ) (b : Y → ℝ) (c : X → R) (d : Y → R) (H : Z → ℝ)
    (hH : FD nz H)
    (ha : FD (prodNext nx nz) (fun v : X × Z => a v.1 * H (nz (c v.1) v.2)))
    (hb : FD (prodNext ny nz) (fun v : Y × Z => b v.1 * H (nz (d v.1) v.2))) :
    FD (prodNext (prodNext nx ny) nz)
      (fun v : (X × Y) × Z => (a v.1.1 * b v.1.2) * H (nz (c v.1.1 + d v.1.2) v.2)) := by
  have h₁ : ∀ ls x, FD nz (fun z => diffs nx ls (fun i => a i * H (nz (c i) z)) x) :=
    fun ls x ks z => (fd_blocks_iff nx nz hx hz ax az _).mp ha ls ks x z
  have h₂ : ∀ rs y, FD nz (fun z => diffs ny rs (fun j => b j * H (nz (d j) z)) y) :=
    fun rs y ks z => (fd_blocks_iff ny nz hy hz ay az _).mp hb rs ks y z
  have blocks := clique_translation_block nx ny nz az a b c d H
    (WilsAction.arbitrary_signed_action nz az hz) hH h₁ h₂
  have hxy (z : X × Y) : prodNext nx ny 0 z = z :=
    Prod.ext (hx z.1) (hy z.2)
  have axy (u v : P × Q) (z : X × Y) :
      prodNext nx ny u (prodNext nx ny v z) = prodNext nx ny (u+v) z :=
    Prod.ext (ax _ _ _) (ay _ _ _)
  let G : (X × Y) × Z → ℝ :=
    fun v => (a v.1.1 * b v.1.2) * H (nz (c v.1.1 + d v.1.2) v.2)
  have hpriv (ks : List R) (z : Z) :
      FD (prodNext nx ny) (fun u => diffs nz ks (fun q => G (u,q)) z) := by
    let F : X × Y → ℝ := fun u => diffs nz ks (fun q => G (u,q)) z
    apply (fd_blocks_iff nx ny hx hy ax ay F).mpr
    intro ls rs x y
    let ds : List (P × Q) := rs.map (fun q => (0,q)) ++ ls.map (fun p => (p,0))
    have hp : (fun q => diffs (prodNext nx ny) ds (fun u => G (u,q)) (x,y)) =
        (fun q => diffs ny rs (fun j => diffs nx ls (fun i => G ((i,j),q)) x) y) := by
      funext q
      exact diffs_blocks_project nx ny hx hy (fun u => G (u,q)) ls rs x y
    calc
      0 ≤ diffs nz ks (fun q => diffs ny rs (fun j =>
          diffs nx ls (fun i => G ((i,j),q)) x) y) z := blocks ls rs x y ks z
      _ = diffs nz ks (fun q => diffs (prodNext nx ny) ds (fun u => G (u,q)) (x,y)) z :=
        congrArg (fun h => diffs nz ks h z) hp.symm
      _ = diffs (prodNext nx ny) ds F (x,y) :=
        diffs_commute (prodNext nx ny) nz G ds ks (x,y) z
      _ = _ := diffs_blocks_project nx ny hx hy F ls rs x y
  apply (fd_blocks_iff (prodNext nx ny) nz hxy hz axy az G).mpr
  intro ds ks w z
  rw [diffs_commute (prodNext nx ny) nz G ds ks w z]
  exact hpriv ks z ds w

#print axioms ActaMixedShift.fd_blocks_iff
#print axioms ActaMixedShift.clique_translation_joint

end ActaMixedShift
