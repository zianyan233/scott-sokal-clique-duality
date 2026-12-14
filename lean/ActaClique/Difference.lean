module

public import ActaClique.Wils
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-! The actual iterated finite-difference cone and its shift operators. -/

@[expose] public section

namespace ActaClique
namespace Difference

open Wils

universe u

variable {Z : Type u} [AddCommMonoid Z]

/-- Translation by a monoid element, acting on real-valued test functions.
For a positive orthant one uses its nonnegative shift monoid. -/
def shift (c : Z) : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun f z := f (z + c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The signed forward difference I - shift c. -/
def delta (c : Z) : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) :=
  LinearMap.id - shift c

/-- Evaluation at a chosen point. -/
def evalAt (z : Z) : (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Arbitrary finite strings of signed differences, including the empty string. -/
def deltaList : List Z → ((Z → ℝ) →ₗ[ℝ] (Z → ℝ))
  | [] => LinearMap.id
  | c :: cs => (delta c).comp (deltaList cs)

/-- Tests consist of finite differences followed by evaluation. -/
def tests (i : List Z × Z) : (Z → ℝ) →ₗ[ℝ] ℝ :=
  (evalAt i.2).comp (deltaList i.1)

def MonotoneDifferences (f : Z → ℝ) : Prop :=
  InCone tests f

@[simp] theorem tests_nil (f : Z → ℝ) (z : Z) : tests ([], z) f = f z := rfl

@[simp] theorem tests_cons (f : Z → ℝ) (z c : Z) (cs : List Z) :
    tests (c :: cs, z) f = tests (cs, z) f - tests (cs, z + c) f := rfl

/-- Shifting a function before a finite difference string is the same as
shifting the evaluation point. Commutativity is used exactly here. -/
theorem tests_shift (f : Z → ℝ) (z c : Z) (cs : List Z) :
    tests (cs, z) (shift c f) = tests (cs, z + c) f := by
  induction cs generalizing z with
  | nil => rfl
  | cons d cs ih =>
      simp only [tests_cons, ih]
      have heq : (z + d) + c = (z + c) + d := add_right_comm z d c
      rw [heq]

/-- Inserting a signed difference at the input appends it to the test string. -/
theorem tests_delta (f : Z → ℝ) (z c : Z) (cs : List Z) :
    tests (cs, z) (delta c f) = tests (cs ++ [c], z) f := by
  induction cs generalizing z with
  | nil => rfl
  | cons d cs ih =>
      change tests (d :: cs, z) (delta c f) =
        tests (d :: (cs ++ [c]), z) f
      simp only [tests_cons, ih]

theorem shiftPreserves (c : Z) : Preserves (tests (Z := Z)) (shift c) := by
  intro f hf i
  rcases i with ⟨cs, z⟩
  rw [tests_shift]
  exact hf (cs, z + c)

theorem deltaPreserves (c : Z) : Preserves (tests (Z := Z)) (delta c) := by
  intro f hf i
  rcases i with ⟨cs, z⟩
  rw [tests_delta]
  exact hf (cs ++ [c], z)

/-- A finite signed shift string is encoded without quotients or convergence. -/
def signedShifts : List (ℝ × Z) → ((Z → ℝ) →ₗ[ℝ] (Z → ℝ))
  | [] => 0
  | (a, c) :: ts => a • shift c + signedShifts ts

def totalVariation : List (ℝ × Z) → ℝ
  | [] => 0
  | (a, _) :: ts => |a| + totalVariation ts

/-- Every finite signed shift sum is bounded in the cone order by its
coefficient total variation. This proves the normality hypotheses instead
of assuming them in the finite-difference application. -/
theorem signedShiftsBound (ts : List (ℝ × Z)) (f : Z → ℝ)
    (hf : MonotoneDifferences f) (i : List Z × Z) :
    -(totalVariation ts * tests i f) ≤ tests i (signedShifts ts f) ∧
      tests i (signedShifts ts f) ≤ totalVariation ts * tests i f := by
  induction ts with
  | nil => simp [signedShifts, totalVariation]
  | cons p ts ih =>
      rcases p with ⟨a, c⟩
      have hs : 0 ≤ tests i (shift c f) := shiftPreserves c hf i
      have hu : tests i (shift c f) ≤ tests i f := by
        have hd := deltaPreserves c hf i
        change 0 ≤ tests i (((LinearMap.id : (Z → ℝ) →ₗ[ℝ] (Z → ℝ)) - shift c) f) at hd
        rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.map_sub] at hd
        exact sub_nonneg.mp hd
      have ha : 0 ≤ |a| := abs_nonneg a
      have hlo : -|a| ≤ a := neg_abs_le a
      have hhi : a ≤ |a| := le_abs_self a
      have hlower :
          -(|a| * tests i f) ≤ a * tests i (shift c f) := by
        calc
          -(|a| * tests i f) = (-|a|) * tests i f := by rw [neg_mul]
          _ ≤ (-|a|) * tests i (shift c f) :=
            mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr ha)
          _ ≤ a * tests i (shift c f) := mul_le_mul_of_nonneg_right hlo hs
      have hupper : a * tests i (shift c f) ≤ |a| * tests i f := by
        calc
          a * tests i (shift c f) ≤ |a| * tests i (shift c f) :=
            mul_le_mul_of_nonneg_right hhi hs
          _ ≤ |a| * tests i f := mul_le_mul_of_nonneg_left hu ha
      rcases ih with ⟨ihL, ihU⟩
      simp only [totalVariation, signedShifts, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.map_add, LinearMap.map_smul, smul_eq_mul, add_mul]
      constructor
      · linarith only [hlower, ihL]
      · linarith only [hupper, ihU]

/-- A normalized signed shift sum (coefficient variation at most one)
has positive identity plus and minus that operator. -/
theorem signedShiftsNormal (ts : List (ℝ × Z)) (hs : totalVariation ts ≤ 1) :
    Preserves (tests (Z := Z)) (LinearMap.id + signedShifts ts) ∧
      Preserves (tests (Z := Z)) (LinearMap.id - signedShifts ts) := by
  constructor
  · intro f hf i
    have h := (signedShiftsBound ts f hf i).1
    have ha : totalVariation ts * tests i f ≤ tests i f := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (hf i)
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.map_add]
    linarith only [h, ha]
  · intro f hf i
    have h := (signedShiftsBound ts f hf i).2
    have ha : totalVariation ts * tests i f ≤ tests i f := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (hf i)
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.map_sub]
    linarith only [h, ha]

/-- Instantiated gluing core for normalized finite signed translation strings.
It derives positivity of the mixed string from the two individual strings. -/
theorem normalizedShiftProduct (as bs : List (ℝ × Z))
    (ha : totalVariation as ≤ 1) (hb : totalVariation bs ≤ 1) (h : Z → ℝ)
    (hh : MonotoneDifferences h)
    (hAh : MonotoneDifferences (signedShifts as h))
    (hBh : MonotoneDifferences (signedShifts bs h)) :
    MonotoneDifferences (signedShifts bs (signedShifts as h)) := by
  have hA := signedShiftsNormal as ha
  have hB := signedShiftsNormal bs hb
  exact productOnCone tests (signedShifts as) (signedShifts bs)
    hA.2 hB.1 hB.2 h hh hAh hBh

end Difference
end ActaClique
