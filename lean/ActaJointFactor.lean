module

public import ActaMixedShift
public import Mathlib.Algebra.Group.Prod

@[expose] public section

namespace ActaMixedShift

section
variable {P Q X : Type*} [AddCommMonoid P] [AddCommMonoid Q]

/-- One copy of a translated pure-block product. Equal branches are kept. -/
abbrev Branch (P Q : Type*) := (P × Q) × List (P × Q)

def leftBranch (p : P) (b : Branch P Q) : Branch P Q :=
  (b.1, (p, 0) :: b.2)

def rightBranch (p : P) (q : Q) (b : Branch P Q) : Branch P Q :=
  (b.1 + (p, 0), (0, q) :: b.2)

def branches : List (P × Q) → List (Branch P Q)
  | [] => [(0, [])]
  | (p,q) :: hs =>
      (branches hs).map (leftBranch p) ++ (branches hs).map (rightBranch p q)

def pureBlock (h : P × Q) : Prop := h.1 = 0 ∨ h.2 = 0

theorem branches_pure (hs : List (P × Q)) (b : Branch P Q)
    (hb : b ∈ branches hs) : ∀ h ∈ b.2, pureBlock h := by
  induction hs generalizing b with
  | nil =>
    simp [branches] at hb
    subst b
    simp
  | cons d ds ih =>
    rcases d with ⟨p,q⟩
    simp only [branches, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · intro h hh
      change h ∈ (p,0) :: c.2 at hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact Or.inr rfl
      · exact ih c hc h hh
    · intro h hh
      change h ∈ (0,q) :: c.2 at hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact Or.inl rfl
      · exact ih c hc h hh

variable (n : P × Q → X → X)

def branchValue (f : X → ℝ) (b : Branch P Q) (x : X) : ℝ :=
  diffs n b.2 f (n b.1 x)

def totalValue (f : X → ℝ) (l : List (Branch P Q)) (x : X) : ℝ :=
  (l.map (fun b => branchValue n f b x)).sum

omit [AddCommMonoid P] [AddCommMonoid Q] in
theorem totalValue_append (f : X → ℝ) (l r : List (Branch P Q)) (x : X) :
    totalValue n f (l ++ r) x = totalValue n f l x + totalValue n f r x := by
  simp only [totalValue, List.map_append, List.sum_append]

variable
  (hn : ∀ (a b : P × Q) (x : X), n a (n b x) = n (a + b) x)

include hn

/-- Moving one left difference past the existing base shift. -/
theorem diff_total_left (p : P) (f : X → ℝ) (l : List (Branch P Q)) (x : X) :
    diff n (p,0) (totalValue n f l) x =
      totalValue n f (l.map (leftBranch p)) x := by
  induction l with
  | nil => simp [totalValue, diff, shift]
  | cons b bs ih =>
    change (branchValue n f b x + totalValue n f bs x) -
      (branchValue n f b (n (p,0) x) + totalValue n f bs (n (p,0) x)) =
      branchValue n f (leftBranch p b) x + totalValue n f (bs.map (leftBranch p)) x
    have hb : branchValue n f (leftBranch p b) x =
        branchValue n f b x - branchValue n f b (n (p,0) x) := by
      change diffs n b.2 f (n b.1 x) -
        diffs n b.2 f (n (p,0) (n b.1 x)) =
        diffs n b.2 f (n b.1 x) - diffs n b.2 f (n b.1 (n (p,0) x))
      rw [hn, hn, add_comm ((p,0) : P × Q) b.1]
    rw [hb, ← ih]
    simp only [diff, shift]
    ring1

/-- The right difference is evaluated after the new left shift. -/
theorem shift_diff_total_right (p : P) (q : Q) (f : X → ℝ)
    (l : List (Branch P Q)) (x : X) :
    shift n (p,0) (diff n (0,q) (totalValue n f l)) x =
      totalValue n f (l.map (rightBranch p q)) x := by
  induction l with
  | nil => simp [totalValue, diff, shift]
  | cons b bs ih =>
    change (branchValue n f b (n (p,0) x) + totalValue n f bs (n (p,0) x)) -
        (branchValue n f b (n (0,q) (n (p,0) x)) +
         totalValue n f bs (n (0,q) (n (p,0) x))) =
      branchValue n f (rightBranch p q b) x + totalValue n f (bs.map (rightBranch p q)) x
    have hc (y : X) : n (0,q) (n b.1 y) = n b.1 (n (0,q) y) := by
      rw [hn, hn, add_comm ((0,q) : P × Q) b.1]
    have hb : branchValue n f (rightBranch p q b) x =
        branchValue n f b (n (p,0) x) -
          branchValue n f b (n (0,q) (n (p,0) x)) := by
      change diffs n b.2 f (n (b.1 + (p,0)) x) -
        diffs n b.2 f (n (0,q) (n (b.1 + (p,0)) x)) =
        diffs n b.2 f (n b.1 (n (p,0) x)) -
        diffs n b.2 f (n b.1 (n (0,q) (n (p,0) x)))
      rw [← hn b.1 (p,0) x, hc]
    rw [hb, ← ih]
    simp only [shift, diff]
    ring1

theorem diff_joint_apply (p : P) (q : Q) (f : X → ℝ) (x : X) :
    diff n (p,q) f x =
      diff n (p,0) f x + shift n (p,0) (diff n (0,q) f) x := by
  have hadd : ((0,q) : P × Q) + (p,0) = (p,q) := by
    ext <;> simp
  simp only [diff, shift, hn, hadd]
  ring1

theorem diffs_joint_factor (h0 : ∀ x, n 0 x = x)
    (hs : List (P × Q)) (f : X → ℝ) :
    diffs n hs f = totalValue n f (branches hs) := by
  induction hs with
  | nil =>
    funext x
    simp [diffs, branches, totalValue, branchValue, h0]
  | cons d ds ih =>
    rcases d with ⟨p,q⟩
    funext x
    simp only [diffs, ih, branches, totalValue_append]
    rw [diff_joint_apply n hn, diff_total_left n hn, shift_diff_total_right n hn]

/-- Nonnegative pure-block difference tests imply every joint test.
Each summand is evaluated at its own shifted basepoint. -/
theorem dmc_of_pure_tests (h0 : ∀ x, n 0 x = x) (f : X → ℝ)
    (h : ∀ hs : List (P × Q), (∀ k ∈ hs, pureBlock k) →
      ∀ x, 0 ≤ diffs n hs f x) :
    ∀ hs x, 0 ≤ diffs n hs f x := by
  intro hs x
  rw [diffs_joint_factor n hn h0]
  have aux (l : List (Branch P Q))
      (hl : ∀ b ∈ l, ∀ k ∈ b.2, pureBlock k) :
      0 ≤ totalValue n f l x := by
    induction l with
    | nil => simp [totalValue]
    | cons b bs ih =>
      change 0 ≤ branchValue n f b x + totalValue n f bs x
      exact add_nonneg (h b.2 (hl b (List.mem_cons.mpr (Or.inl rfl))) (n b.1 x))
        (ih (fun c hc => hl c (List.mem_cons_of_mem b hc)))
  exact aux _ (fun b hb => branches_pure hs b hb)

#print axioms ActaMixedShift.branches_pure
#print axioms ActaMixedShift.diffs_joint_factor
#print axioms ActaMixedShift.dmc_of_pure_tests

end
end ActaMixedShift
