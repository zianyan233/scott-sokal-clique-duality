module

public import ActaCliqueAdapter
public import ActaClique.Difference
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ActaMixedShift

namespace WilsAction
open ActaClique.Difference

variable {R Z : Type*} [AddCommMonoid R]

def rescale (c : ℝ) (L : List (ℝ × R)) : List (ℝ × R) :=
  L.map (fun t => (c * t.1, t.2))

omit [AddCommMonoid R] in
theorem variation_nonneg (L : List (ℝ × R)) :
    0 ≤ totalVariation L := by
  induction L with
  | nil => exact le_refl 0
  | cons t L ih =>
    rcases t with ⟨a,u⟩
    exact add_nonneg (abs_nonneg a) ih

omit [AddCommMonoid R] in
theorem variation_rescale (c : ℝ) (L : List (ℝ × R)) :
    totalVariation (rescale c L) = |c| * totalVariation L := by
  induction L with
  | nil => simp [rescale, totalVariation]
  | cons t L ih =>
    rcases t with ⟨a,u⟩
    change |c * a| + totalVariation (rescale c L) =
      |c| * (|a| + totalVariation L)
    rw [abs_mul, ih, mul_add]

theorem signedShifts_rescale (c : ℝ) (L : List (ℝ × R)) (f : R → ℝ) :
    signedShifts (rescale c L) f = c • (signedShifts L f) := by
  induction L with
  | nil =>
    funext x
    simp [rescale, signedShifts]
  | cons t L ih =>
    rcases t with ⟨a,u⟩
    funext x
    change (c*a) * f (x+u) + signedShifts (rescale c L) f x =
      c * (a * f (x+u) + signedShifts L f x)
    rw [ih]
    change (c*a) * f (x+u) + c * signedShifts L f x =
      c * (a * f (x+u) + signedShifts L f x)
    ring1

theorem monotone_smul (c : ℝ) (hc : 0 ≤ c) (f : R → ℝ)
    (hf : MonotoneDifferences f) : MonotoneDifferences (c • f) := by
  intro i
  simpa only [LinearMap.map_smul, smul_eq_mul] using mul_nonneg hc (hf i)

theorem monoid_arbitrary (L M : List (ℝ × R)) (f : R → ℝ)
    (hf : MonotoneDifferences f)
    (hL : MonotoneDifferences (signedShifts L f))
    (hM : MonotoneDifferences (signedShifts M f)) :
    MonotoneDifferences (signedShifts M (signedShifts L f)) := by
  let a : ℝ := 1 / (1 + totalVariation L)
  let b : ℝ := 1 / (1 + totalVariation M)
  have da : 0 < 1 + totalVariation L := by linarith [variation_nonneg L]
  have db : 0 < 1 + totalVariation M := by linarith [variation_nonneg M]
  have ha : 0 < a := div_pos zero_lt_one da
  have hb : 0 < b := div_pos zero_lt_one db
  have vL : totalVariation (rescale a L) ≤ 1 := by
    rw [variation_rescale, abs_of_pos ha]
    change (1 / (1 + totalVariation L)) * totalVariation L ≤ 1
    rw [one_div, inv_mul_le_iff₀ da]
    linarith
  have vM : totalVariation (rescale b M) ≤ 1 := by
    rw [variation_rescale, abs_of_pos hb]
    change (1 / (1 + totalVariation M)) * totalVariation M ≤ 1
    rw [one_div, inv_mul_le_iff₀ db]
    linarith
  have hLa : MonotoneDifferences (signedShifts (rescale a L) f) := by
    rw [signedShifts_rescale]
    exact monotone_smul a ha.le _ hL
  have hMb : MonotoneDifferences (signedShifts (rescale b M) f) := by
    rw [signedShifts_rescale]
    exact monotone_smul b hb.le _ hM
  have h := normalizedShiftProduct (rescale a L) (rescale b M) vL vM f hf hLa hMb
  rw [signedShifts_rescale, signedShifts_rescale, LinearMap.map_smul, smul_smul] at h
  intro i
  have hi := h i
  rw [LinearMap.map_smul, smul_eq_mul] at hi
  exact nonneg_of_mul_nonneg_right hi (mul_pos hb ha)

variable (nz : R → Z → Z)
  (nadd : ∀ (a b : R) (z : Z), nz a (nz b z) = nz (a+b) z)

def pull (z : Z) (f : Z → ℝ) : R → ℝ := fun u => f (nz u z)

include nadd

theorem pull_test (z : Z) (f : Z → ℝ) (hs : List R) (u : R) :
    tests (hs,u) (pull nz z f) = diffs nz hs f (nz u z) := by
  induction hs generalizing u with
  | nil => rfl
  | cons k hs ih =>
    simp only [tests_cons, diffs, diff, ActaMixedShift.shift, ih]
    rw [nadd, add_comm k u]

theorem pull_op (z : Z) (f : Z → ℝ) (L : List (ℝ × R)) :
    pull nz z (signedOp nz L f) = signedShifts L (pull nz z f) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨a,c⟩
    funext u
    change a * f (nz c (nz u z)) + pull nz z (signedOp nz L f) u =
      a * f (nz (u+c) z) + signedShifts L (pull nz z f) u
    rw [ih, nadd, add_comm c u]

/-- Exact signed-op hypothesis consumed by clique_translation_block. -/
theorem arbitrary_signed_action (hzero : ∀ z, nz 0 z = z)
    (f : Z → ℝ) (L M : List (ℝ × R))
    (hf : FD nz f) (hL : FD nz (signedOp nz L f))
    (hM : FD nz (signedOp nz M f)) :
    FD nz (signedOp nz M (signedOp nz L f)) := by
  have hp (g : Z → ℝ) (hg : FD nz g) (z : Z) :
      MonotoneDifferences (pull nz z g) := by
    rintro ⟨hs,u⟩
    rw [pull_test nz nadd]
    exact hg hs (nz u z)
  intro hs z
  have hL' := hp _ hL z
  have hM' := hp _ hM z
  rw [pull_op nz nadd] at hL' hM'
  have h := monoid_arbitrary L M (pull nz z f) (hp f hf z) hL' hM'
  have hi := h (hs, (0 : R))
  rw [← pull_op nz nadd, ← pull_op nz nadd, pull_test nz nadd, hzero] at hi
  exact hi

#print axioms ActaMixedShift.WilsAction.monoid_arbitrary
#print axioms ActaMixedShift.WilsAction.pull_test
#print axioms ActaMixedShift.WilsAction.pull_op
#print axioms ActaMixedShift.WilsAction.arbitrary_signed_action

end WilsAction
end ActaMixedShift
