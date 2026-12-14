module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring.Basic

/-! Local algebra only: no Wils positivity, Schur reduction, or smooth CM claim. -/
@[expose] public section

namespace ActaMixedShift

universe u v w z

def shift {P : Type u} {X : Type v} (next : P → X → X)
    (h : P) (f : X → ℝ) : X → ℝ := fun x => f (next h x)

def diff {P : Type u} {X : Type v} (next : P → X → X)
    (h : P) (f : X → ℝ) : X → ℝ := fun x => f x - shift next h f x

def diffs {P : Type u} {X : Type v} (next : P → X → X) :
    List P → (X → ℝ) → (X → ℝ)
  | [], f => f
  | h :: hs, f => diff next h (diffs next hs f)

def prodNext {P : Type u} {Q : Type v} {X : Type w} {Y : Type z}
    (nx : P → X → X) (ny : Q → Y → Y) :
    P × Q → X × Y → X × Y :=
  fun h x => (nx h.1 x.1, ny h.2 x.2)

/-- Mixed direction difference is the sum of two block differences,
with a shift on the second. Only the zero-action laws are needed. -/
theorem diff_prod_apply
    {P : Type u} {Q : Type v} {X : Type w} {Y : Type z}
    [Zero P] [Zero Q] (nx : P → X → X) (ny : Q → Y → Y)
    (hx : ∀ x, nx 0 x = x) (hy : ∀ y, ny 0 y = y)
    (p : P) (q : Q) (f : X × Y → ℝ) (x : X) (y : Y) :
    diff (prodNext nx ny) (p, q) f (x, y) =
      diff (prodNext nx ny) (p, 0) f (x, y) +
        shift (prodNext nx ny) (p, 0)
          (diff (prodNext nx ny) (0, q) f) (x, y) := by
  simp only [diff, shift, prodNext, hx, hy]
  ring1

/-- A list retains multiplicities and repeated shifts. -/
def signedEval {Q : Type u} {Y : Type v}
    (ny : Q → Y → Y) (H : Y → ℝ) (y : Y) : List (ℝ × Q) → ℝ
  | [] => 0
  | t :: ts => t.1 * H (ny t.2 y) + signedEval ny H y ts

theorem signedEval_append {Q : Type u} {Y : Type v}
    (ny : Q → Y → Y) (H : Y → ℝ) (y : Y)
    (l r : List (ℝ × Q)) :
    signedEval ny H y (l ++ r) = signedEval ny H y l + signedEval ny H y r := by
  induction l with
  | nil => simp [signedEval]
  | cons t ts ih =>
    simp only [List.cons_append, signedEval, ih, add_assoc]

def negateTerms {Q : Type u} (l : List (ℝ × Q)) : List (ℝ × Q) :=
  l.map (fun t => (-t.1, t.2))

theorem signedEval_negate {Q : Type u} {Y : Type v}
    (ny : Q → Y → Y) (H : Y → ℝ) (y : Y) (l : List (ℝ × Q)) :
    signedEval ny H y (negateTerms l) = -signedEval ny H y l := by
  induction l with
  | nil => simp [signedEval, negateTerms]
  | cons t ts ih =>
    change (-t.1) * H (ny t.2 y) + signedEval ny H y (negateTerms ts) =
      -(t.1 * H (ny t.2 y) + signedEval ny H y ts)
    rw [ih]
    ring1

def privateTerms {P : Type u} {X : Type v} {Q : Type w}
    (nx : P → X → X) (a : X → ℝ) (c : X → Q) :
    List P → X → List (ℝ × Q)
  | [], x => [(a x, c x)]
  | h :: hs, x =>
      privateTerms nx a c hs x ++ negateTerms (privateTerms nx a c hs (nx h x))

theorem diffs_private_apply
    {P : Type u} {X : Type v} {Q : Type w} {Y : Type z}
    (nx : P → X → X) (ny : Q → Y → Y)
    (a : X → ℝ) (c : X → Q) (H : Y → ℝ)
    (hs : List P) (x : X) (y : Y) :
    diffs nx hs (fun x' => a x' * H (ny (c x') y)) x =
      signedEval ny H y (privateTerms nx a c hs x) := by
  induction hs generalizing x with
  | nil => simp [diffs, signedEval, privateTerms]
  | cons h hs ih =>
    simp only [diffs, diff, shift, privateTerms, signedEval_append, signedEval_negate, ih,
      sub_eq_add_neg]

#print axioms ActaMixedShift.diff_prod_apply
#print axioms ActaMixedShift.signedEval_append
#print axioms ActaMixedShift.signedEval_negate
#print axioms ActaMixedShift.diffs_private_apply

end ActaMixedShift
