module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# The finite rational rank core for the octahedral Scott–Sokal witness

Ground vertex g is (0,1,0); b is (1,0,0); a is (0,0,1).
The three other vertices are O₁, O₂, O₃, with potentials u,v,w.
Monomial order is bb, uu, bu, vv, bv, ww, bw, uv, uw, vw.

This file contains no analytic complete-monotonicity statement.
-/

namespace ActaOctahedral

inductive Vertex where
  | g | b | a | o1 | o2 | o3
  deriving DecidableEq

inductive Edge where
  | gb | ga | ba | ug | ua | vb | va | wg | wb | uv | uw | vw
  deriving DecidableEq

def ends : Edge → Vertex × Vertex
  | .gb => (.b, .g)
  | .ga => (.a, .g)
  | .ba => (.b, .a)
  | .ug => (.o1, .g)
  | .ua => (.o1, .a)
  | .vb => (.o2, .b)
  | .va => (.o2, .a)
  | .wg => (.o3, .g)
  | .wb => (.o3, .b)
  | .uv => (.o1, .o2)
  | .uw => (.o1, .o3)
  | .vw => (.o2, .o3)

def edges : List Edge :=
  [.gb, .ga, .ba, .ug, .ua, .vb, .va, .wg, .wb, .uv, .uw, .vw]

def adjacent (x y : Vertex) : Bool :=
  edges.any fun e =>
    let p := ends e
    (decide (x = p.1) && decide (y = p.2)) ||
    (decide (x = p.2) && decide (y = p.1))

def part : Vertex → Nat
  | .g => 0
  | .b => 1
  | .a => 2
  | .o1 => 1
  | .o2 => 0
  | .o3 => 2

theorem adjacency_is_complete_tripartite (x y : Vertex) :
    adjacent x y = decide (part x ≠ part y) := by
  cases x <;> cases y <;> decide

def val (b a u v w : ℚ) : Vertex → ℚ
  | .g => 0
  | .b => b
  | .a => a
  | .o1 => u
  | .o2 => v
  | .o3 => w

def edgeDiff (e : Edge) (b a u v w : ℚ) : ℚ :=
  val b a u v w (ends e).1 - val b a u v w (ends e).2

def edgeSquare (e : Edge) (b a u v w : ℚ) : ℚ :=
  edgeDiff e b a u v w ^ 2

/-- Negative on gb, positive on ga and ba. -/
def signedStress (b a u v w : ℚ) : ℚ :=
  2 * edgeSquare .ga b a u v w + 2 * edgeSquare .ba b a u v w
    - edgeSquare .gb b a u v w

theorem stress_is_rank_one_square (b a u v w : ℚ) :
    signedStress b a u v w = (b - 2 * a)^2 := by
  simp only [signedStress, edgeSquare, edgeDiff, ends, val]
  ring1

theorem stress_psd (b a u v w : ℚ) : 0 ≤ signedStress b a u v w := by
  rw [stress_is_rank_one_square]
  exact sq_nonneg _

theorem stress_kernel (b a u v w : ℚ) :
    signedStress b a u v w = 0 ↔ a = b / 2 := by
  rw [stress_is_rank_one_square]
  constructor
  · intro h
    have hz : b - 2 * a = 0 := sq_eq_zero_iff.mp h
    exact (eq_div_iff (show (2 : ℚ) ≠ 0 from two_ne_zero)).2
      ((mul_comm a 2).trans (sub_eq_zero.mp hz).symm)
  · intro h
    rw [h]
    ring1

structure Lin where
  cb : ℚ
  cu : ℚ
  cv : ℚ
  cw : ℚ

def linEval (l : Lin) (b u v w : ℚ) : ℚ :=
  l.cb * b + l.cu * u + l.cv * v + l.cw * w

def restrictedLin : Edge → Lin
  | .gb => ⟨1, 0, 0, 0⟩
  | .ga => ⟨1/2, 0, 0, 0⟩
  | .ba => ⟨1/2, 0, 0, 0⟩
  | .ug => ⟨0, 1, 0, 0⟩
  | .ua => ⟨-(1/2), 1, 0, 0⟩
  | .vb => ⟨-1, 0, 1, 0⟩
  | .va => ⟨-(1/2), 0, 1, 0⟩
  | .wg => ⟨0, 0, 0, 1⟩
  | .wb => ⟨-1, 0, 0, 1⟩
  | .uv => ⟨0, 1, -1, 0⟩
  | .uw => ⟨0, 1, 0, -1⟩
  | .vw => ⟨0, 0, 1, -1⟩

theorem edge_diff_on_kernel (e : Edge) (b u v w : ℚ) :
    edgeDiff e b (b/2) u v w = linEval (restrictedLin e) b u v w := by
  cases e <;> simp only [edgeDiff, ends, val, linEval, restrictedLin] <;> ring1

inductive Mon where
  | bb | uu | bu | vv | bv | ww | bw | uv | uw | vw
  deriving DecidableEq

abbrev Row := Mon → ℚ

def quadCoeff (l : Lin) : Row
  | .bb => l.cb ^ 2
  | .uu => l.cu ^ 2
  | .bu => 2 * l.cb * l.cu
  | .vv => l.cv ^ 2
  | .bv => 2 * l.cb * l.cv
  | .ww => l.cw ^ 2
  | .bw => 2 * l.cb * l.cw
  | .uv => 2 * l.cu * l.cv
  | .uw => 2 * l.cu * l.cw
  | .vw => 2 * l.cv * l.cw

def evalRow (r : Row) (b u v w : ℚ) : ℚ :=
  r .bb * b^2 + r .uu * u^2 + r .bu * b*u + r .vv * v^2 + r .bv * b*v
    + r .ww * w^2 + r .bw * b*w + r .uv * u*v + r .uw * u*w + r .vw * v*w

def edgeRow (e : Edge) : Row := quadCoeff (restrictedLin e)

theorem eval_quadCoeff (l : Lin) (b u v w : ℚ) :
    evalRow (quadCoeff l) b u v w = (linEval l b u v w)^2 := by
  simp only [evalRow, quadCoeff, linEval]
  ring1

theorem edge_row_is_restricted_square (e : Edge) (b u v w : ℚ) :
    evalRow (edgeRow e) b u v w = edgeSquare e b (b/2) u v w := by
  unfold edgeRow edgeSquare
  rw [eval_quadCoeff, edge_diff_on_kernel]

/-- Only ten of the twelve edge rows are needed. -/
def mix (c : Edge → ℚ) : Row :=
  c .gb • edgeRow .gb + c .ug • edgeRow .ug + c .ua • edgeRow .ua
    + c .vb • edgeRow .vb + c .va • edgeRow .va + c .wg • edgeRow .wg
    + c .wb • edgeRow .wb + c .uv • edgeRow .uv + c .uw • edgeRow .uw
    + c .vw • edgeRow .vw

def vMass (p : Row) : ℚ := p .vv + p .uv/2 + p .vw/2

def unmix (p : Row) : Edge → ℚ
  | .gb => p .bb + p .bu/4 + 3 * p .bv/4 + vMass p/2 + p .bw/2
  | .ga => 0
  | .ba => 0
  | .ug => p .uu + p .bu + p .uv/2 + p .uw/2
  | .ua => -p .bu
  | .vb => -p .bv - vMass p
  | .va => p .bv + 2 * vMass p
  | .wg => p .ww + p .bw/2 + p .uw/2 + p .vw/2
  | .wb => -p .bw/2
  | .uv => -p .uv/2
  | .uw => -p .uw/2
  | .vw => -p .vw/2

theorem mix_unmix (p : Row) : mix (unmix p) = p := by
  funext m
  simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases m <;> norm_num [edgeRow, quadCoeff, restrictedLin, unmix, vMass] <;> ring1

theorem full_coefficient_space : Submodule.span ℚ (Set.range edgeRow) = ⊤ := by
  apply top_unique
  intro p _
  let P : Submodule ℚ Row := Submodule.span ℚ (Set.range edgeRow)
  change p ∈ P
  have he (e : Edge) : edgeRow e ∈ P := by
    exact Submodule.subset_span ⟨e, rfl⟩
  have hs (e : Edge) : unmix p e • edgeRow e ∈ P :=
    P.smul_mem _ (he e)
  have h01 := P.add_mem (hs .gb) (hs .ug)
  have h02 := P.add_mem h01 (hs .ua)
  have h03 := P.add_mem h02 (hs .vb)
  have h04 := P.add_mem h03 (hs .va)
  have h05 := P.add_mem h04 (hs .wg)
  have h06 := P.add_mem h05 (hs .wb)
  have h07 := P.add_mem h06 (hs .uv)
  have h08 := P.add_mem h07 (hs .uw)
  have h09 := P.add_mem h08 (hs .vw)
  have h : mix (unmix p) ∈ P := h09
  rw [mix_unmix] at h
  exact h

end ActaOctahedral

#print axioms ActaOctahedral.adjacency_is_complete_tripartite
#print axioms ActaOctahedral.stress_is_rank_one_square
#print axioms ActaOctahedral.stress_psd
#print axioms ActaOctahedral.stress_kernel
#print axioms ActaOctahedral.edge_row_is_restricted_square
#print axioms ActaOctahedral.mix_unmix
#print axioms ActaOctahedral.full_coefficient_space
