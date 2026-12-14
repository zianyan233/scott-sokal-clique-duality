module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A measure-free, Archimedean form of the Wils argument. -/

@[expose] public section

namespace ActaClique
namespace Wils

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type v}

/-- The cone defined by a family of linear inequalities. In the application,
each test is an iterated finite difference followed by evaluation. -/
def InCone (tests : ι → E →ₗ[ℝ] ℝ) (x : E) : Prop :=
  ∀ i, 0 ≤ tests i x

/-- A linear operator preserving each vector's membership in the test cone. -/
def Preserves (tests : ι → E →ₗ[ℝ] ℝ) (F : E →ₗ[ℝ] E) : Prop :=
  ∀ ⦃x⦄, InCone tests x → InCone tests (F x)

private theorem cone_add {tests : ι → E →ₗ[ℝ] ℝ} {x y : E}
    (hx : InCone tests x) (hy : InCone tests y) :
    InCone tests (x + y) := by
  intro i
  rw [(tests i).map_add]
  exact add_nonneg (hx i) (hy i)

private theorem cone_smul {tests : ι → E →ₗ[ℝ] ℝ} {x : E} {a : ℝ}
    (ha : 0 ≤ a) (hx : InCone tests x) : InCone tests (a • x) := by
  intro i
  rw [(tests i).map_smul]
  exact mul_nonneg ha (hx i)

/-- The centered two-step polynomial in the perturbation map. Coefficients
live in ℝ, so the n = 0 case uses ordinary subtraction, not Nat subtraction. -/
def wPolynomial (D : E →ₗ[ℝ] E) (y : E) (n : ℕ) (a : ℝ) : E :=
  (a ^ 2 + (n : ℝ)) • y + (2 * a * (n : ℝ)) • D y +
    ((n : ℝ) * ((n : ℝ) - 1)) • D (D y)

/-- The precise two-branch polynomial recurrence, verified against an arbitrary
real linear functional. The opposite cubic terms cancel. -/
theorem wPolynomialRecurrence
    (test : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E) (y : E) (n : ℕ) (a : ℝ) :
    2 * test (wPolynomial D y (n + 1) a) =
      test (((LinearMap.id : E →ₗ[ℝ] E) + D) (wPolynomial D y n (a + 1))) +
      test (((LinearMap.id : E →ₗ[ℝ] E) - D) (wPolynomial D y n (a - 1))) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    wPolynomial, LinearMap.map_add, LinearMap.map_sub, LinearMap.map_smul,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Both branches preserve the cone, so the recurrence propagates positivity. -/
theorem wPolynomialInCone (tests : ι → E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (hplus : Preserves tests (LinearMap.id + D))
    (hminus : Preserves tests (LinearMap.id - D))
    (y : E) (hy : InCone tests y) (n : ℕ) (a : ℝ) :
    InCone tests (wPolynomial D y n a) := by
  induction n generalizing a with
  | zero =>
      simpa [wPolynomial] using (cone_smul (tests := tests) (sq_nonneg a) hy)
  | succ n ih =>
      intro i
      have h₁ := hplus (ih (a + 1)) i
      have h₂ := hminus (ih (a - 1)) i
      have hEq := wPolynomialRecurrence (tests i) D y n a
      linarith only [h₁, h₂, hEq]

/-- The n → ∞ step can be done without topology: Archimedean growth at a
single test excludes a negative coefficient of n. -/
theorem secondIteratePreserves (tests : ι → E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (hplus : Preserves tests (LinearMap.id + D))
    (hminus : Preserves tests (LinearMap.id - D)) :
    Preserves tests (D.comp D) := by
  intro y hy i
  change 0 ≤ tests i (D (D y))
  by_contra hn
  have hn' : tests i (D (D y)) < 0 := lt_of_not_ge hn
  have hden : 0 < -(tests i (D (D y))) := neg_pos.mpr hn'
  obtain ⟨n, hnBig⟩ := exists_nat_gt (tests i y / (-(tests i (D (D y)))))
  have hBig : tests i y < (n : ℝ) * (-(tests i (D (D y)))) :=
    (div_lt_iff₀ hden).mp hnBig
  have hpoly := wPolynomialInCone tests D hplus hminus y hy (n + 1) 0 i
  have hfact :
      tests i (wPolynomial D y (n + 1) 0) =
        ((n : ℝ) + 1) * (tests i y + (n : ℝ) * tests i (D (D y))) := by
    simp only [wPolynomial, LinearMap.map_add, LinearMap.map_smul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hfact] at hpoly
  have hnp : 0 < (n : ℝ) + 1 :=
    Nat.cast_add_one_pos n
  have hneg : tests i y + (n : ℝ) * tests i (D (D y)) < 0 := by
    rw [mul_neg] at hBig
    linarith only [hBig]
  exact (not_lt_of_ge hpoly) (mul_neg_of_pos_of_neg hnp hneg)

/-- A discrete convex real sequence bounded above cannot have a positive
first step. The proof derives a uniform slope and forces linear growth. -/
theorem boundedConvexFirst (s : ℕ → ℝ) (M : ℝ)
    (hupper : ∀ n, s n ≤ M)
    (hconvex : ∀ n, 0 ≤ s (n + 2) - 2 * s (n + 1) + s n) : s 1 ≤ s 0 := by
  have hslope : ∀ n, s 1 - s 0 ≤ s (n + 1) - s n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        change s 1 - s 0 ≤ s (n + 2) - s (n + 1)
        linarith only [ih, hconvex n]
  have hgrowth : ∀ n : ℕ, s 0 + (n : ℝ) * (s 1 - s 0) ≤ s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith only [ih, hslope n]
  by_contra hn
  have hpos : 0 < s 1 - s 0 := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨n, hnBig⟩ := exists_nat_gt ((M - s 0) / (s 1 - s 0))
  have hBig : M - s 0 < (n : ℝ) * (s 1 - s 0) :=
    (div_lt_iff₀ hpos).mp hnBig
  linarith only [hBig, hgrowth n, hupper n]

/-- An explicit iterate avoids any noncommutative power notation. -/
def orbit (U : E →ₗ[ℝ] E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => U (orbit U x n)

private theorem orbitInCone {tests : ι → E →ₗ[ℝ] ℝ} {U : E →ₗ[ℝ] E}
    (hU : Preserves tests U) {x : E} (hx : InCone tests x) (n : ℕ) :
    InCone tests (orbit U x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hU ih

/-- Ordered-space core: if the test cone contains both x and h - x, and
contains B h, then an operator with positive I±B also has B x in the cone.
No positivity of B on arbitrary vectors is assumed. -/
theorem normalOperatorCone (tests : ι → E →ₗ[ℝ] ℝ) (B : E →ₗ[ℝ] E)
    (hplus : Preserves tests (LinearMap.id + B))
    (hminus : Preserves tests (LinearMap.id - B))
    {x h : E} (hx : InCone tests x) (hdom : InCone tests (h - x))
    (hBh : InCone tests (B h)) : InCone tests (B x) := by
  let U : E →ₗ[ℝ] E := LinearMap.id - B
  have hU : Preserves tests U := hminus
  have hsq : Preserves tests (B.comp B) :=
    secondIteratePreserves tests B hplus hminus
  have hbound : ∀ n, InCone tests (h - orbit U x n) := by
    intro n
    induction n with
    | zero => exact hdom
    | succ n ih =>
        have heq :
            h - orbit U x (n + 1) = B h + U (h - orbit U x n) := by
          change h - U (orbit U x n) = B h + U (h - orbit U x n)
          simp only [U, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.map_sub]
          abel
        rw [heq]
        exact cone_add hBh (hU ih)
  intro i
  let s : ℕ → ℝ := fun n => tests i (orbit U x n)
  have hupper : ∀ n, s n ≤ tests i h := by
    intro n
    have ht := hbound n i
    rw [(tests i).map_sub] at ht
    change s n ≤ tests i h
    exact sub_nonneg.mp ht
  have hconvex : ∀ n, 0 ≤ s (n + 2) - 2 * s (n + 1) + s n := by
    intro n
    have hs := hsq (orbitInCone hU hx n) i
    change 0 ≤ tests i (B (B (orbit U x n))) at hs
    change 0 ≤ tests i (U (U (orbit U x n))) -
      2 * tests i (U (orbit U x n)) + tests i (orbit U x n)
    simp only [U, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.map_sub]
    linarith only [hs]
  have h0 := boundedConvexFirst s (tests i h) hupper hconvex
  change tests i (U x) ≤ tests i x at h0
  simp only [U, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.map_sub] at h0
  linarith only [h0]

/-- Algebraic product used in the clique proof. Positivity of I - A supplies
the upper bound A h ≤ h in cone order; positivity of B A h is derived. -/
theorem productOnCone (tests : ι → E →ₗ[ℝ] ℝ) (A B : E →ₗ[ℝ] E)
    (hAminus : Preserves tests (LinearMap.id - A))
    (hBplus : Preserves tests (LinearMap.id + B))
    (hBminus : Preserves tests (LinearMap.id - B))
    (h : E) (hh : InCone tests h)
    (hAh : InCone tests (A h)) (hBh : InCone tests (B h)) :
    InCone tests (B (A h)) := by
  exact normalOperatorCone tests B hBplus hBminus hAh (hAminus hh) hBh

end Wils
end ActaClique
