module

public import ActaJointFactor

@[expose] public section

namespace ActaMixedShift

def FD {P X : Type*} (nx : P → X → X) (f : X → ℝ) : Prop :=
  ∀ hs x, 0 ≤ diffs nx hs f x

def signedOp {P X : Type*} (nx : P → X → X) (l : List (ℝ × P))
    (f : X → ℝ) : X → ℝ := fun x => signedEval nx f x l

theorem signedEval_mul_commute {P X : Type*}
    (n : P → X → X) (comm : ∀ h k x, n h (n k x) = n k (n h x))
    (l : List (ℝ × P)) (H : X → ℝ) (z : X) (k : P) (b : ℝ) :
    signedEval n (fun w => b * H (n k w)) z l =
      b * signedEval n H (n k z) l := by
  induction l with
  | nil => simp [signedEval]
  | cons t ts ih =>
    simp only [signedEval, ih, comm k t.2 z]
    ring1

/-- Compute the two private blocks exactly, with no cone assumptions. -/
theorem private_composite
    {P Q R X Y Z : Type*} [AddCommMonoid R]
    (nx : P → X → X) (ny : Q → Y → Y) (nz : R → Z → Z)
    (nadd : ∀ h k z, nz h (nz k z) = nz (h + k) z)
    (a : X → ℝ) (b : Y → ℝ) (c : X → R) (d : Y → R)
    (H : Z → ℝ) (ls : List P) (rs : List Q) (x : X) (y : Y) :
    (fun z => diffs ny rs (fun j =>
      diffs nx ls (fun i => (a i * b j) * H (nz (c i + d j) z)) x) y) =
    signedOp nz (privateTerms ny b d rs y)
      (signedOp nz (privateTerms nx a c ls x) H) := by
  have hc : ∀ h k z, nz h (nz k z) = nz k (nz h z) := by
    intro h k z
    rw [nadd, nadd, add_comm h k]
  funext z
  have hi : (fun j =>
      diffs nx ls (fun i => (a i * b j) * H (nz (c i + d j) z)) x) =
      (fun j => b j * signedOp nz (privateTerms nx a c ls x) H (nz (d j) z)) := by
    funext j
    have hf : (fun i => (a i * b j) * H (nz (c i + d j) z)) =
        (fun i => a i * ((fun w => b j * H (nz (d j) w)) (nz (c i) z))) := by
      funext i
      simp only [nadd, add_comm (d j) (c i), mul_assoc]
    rw [hf, diffs_private_apply nx nz a c (fun w => b j * H (nz (d j) w)) ls x z]
    exact signedEval_mul_commute nz hc _ H z (d j) (b j)
  rw [hi]
  exact diffs_private_apply ny nz b d _ rs y z

/-- The block formulation, consuming the exact signed-op Wils interface.
The interface is a proof parameter, not a new axiom. -/
theorem clique_translation_block
    {P Q R X Y Z : Type*} [AddCommMonoid R]
    (nx : P → X → X) (ny : Q → Y → Y) (nz : R → Z → Z)
    (nadd : ∀ h k z, nz h (nz k z) = nz (h + k) z)
    (a : X → ℝ) (b : Y → ℝ) (c : X → R) (d : Y → R)
    (H : Z → ℝ)
    (wils : ∀ (f : Z → ℝ) (L M : List (ℝ × R)),
       FD nz f → FD nz (signedOp nz L f) → FD nz (signedOp nz M f) →
       FD nz (signedOp nz M (signedOp nz L f)))
    (hH : FD nz H)
    (h₁ : ∀ ls x, FD nz (fun z => diffs nx ls (fun i => a i * H (nz (c i) z)) x))
    (h₂ : ∀ rs y, FD nz (fun z => diffs ny rs (fun j => b j * H (nz (d j) z)) y)) :
    ∀ ls rs x y, FD nz (fun z => diffs ny rs (fun j =>
      diffs nx ls (fun i => (a i * b j) * H (nz (c i + d j) z)) x) y) := by
  intro ls rs x y
  rw [private_composite nx ny nz nadd]
  apply wils H _ _ hH
  · have e : (fun z => diffs nx ls (fun i => a i * H (nz (c i) z)) x) =
        signedOp nz (privateTerms nx a c ls x) H := by
      funext z
      exact diffs_private_apply nx nz a c H ls x z
    rw [← e]
    exact h₁ ls x
  · have e : (fun z => diffs ny rs (fun j => b j * H (nz (d j) z)) y) =
        signedOp nz (privateTerms ny b d rs y) H := by
      funext z
      exact diffs_private_apply ny nz b d H rs y z
    rw [← e]
    exact h₂ rs y

#print axioms ActaMixedShift.signedEval_mul_commute
#print axioms ActaMixedShift.private_composite
#print axioms ActaMixedShift.clique_translation_block

end ActaMixedShift
