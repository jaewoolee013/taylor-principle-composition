import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BLP

structure Params where
  h : ℝ
  g : ℝ
  r : ℝ
  b : ℝ
  k : ℝ
  v : ℝ
  p : ℝ
  y : ℝ
  hh : 0 < h
  hH : h < 1
  hg : 0 < g
  hG : g < 1
  hr : 0 < r
  hR : r < 1
  hb : 0 < b
  hB : b < 1
  hk : 0 < k
  hv : 0 < v
  hp : 0 ≤ p
  hy : 0 ≤ y

namespace Params

variable (m : Params)
def A : ℝ := 1 + (1-m.h)*m.v
def B : ℝ := m.r + (1-m.r)*m.p
def D : ℝ := (1-m.h)*(1-m.r)*m.y
def GTP : Prop := m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y > 1
/-- Unnormalised characteristic determinant, β times the monic polynomial. -/
def F (z : ℂ) : ℂ :=
  (z-1)*(m.b*z-1)*(z-m.h)*(z-m.g)*(z-m.r) +
  m.D*z^2*(z-m.g)*(1-m.b*z) +
  m.k*z^2*(m.A*z-m.h)*(m.B-z)

end Params
end BLP
