import BLP.Cayley
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace BLP.Params
noncomputable section
variable (m : Params)

def prodLag : ℝ := m.h*m.g*m.r
def pairs : ℝ := m.h*m.g + m.g*m.r + m.h*m.r
def S : ℝ := m.b*(1-m.h)*(1-m.g)*(1-m.r) -
    (1-m.b)*(1-m.pairs+2*m.prodLag) - m.b*m.D - m.k*m.A
def T : ℝ := m.b*(2-m.h-m.g-m.r)+m.prodLag - (1-m.b) - m.b*m.D - m.k*m.A
def C2 : ℝ := -(1-m.b)*(1-m.h)*(1-m.g)*(1-m.r) +
    m.D*(1-m.b-m.b*(1-m.g)) + m.k*(m.A*(m.B-1)-(m.A-m.h))
def J (u : ℝ) : ℝ := m.C2-m.q0 + 2*(m.S-m.T)*u + 4*m.prodLag*u^2
def K (u : ℝ) : ℝ := m.q0 - 2*m.S*u + 4*(m.b-m.prodLag)*u^2

def circleValue (t : ℝ) : ℂ :=
  m.F (Complex.exp (↑t*Complex.I)) / (Complex.exp (↑t*Complex.I))^3

/-- Algebraic form of (13) ⇒ (14) at nonreal points. -/
def Pass : Prop := ∀ u : ℝ, 0 < u → u < 2 → m.J u = 0 → 0 < m.K u
def Clear : Prop := ∀ z : ℂ, ‖z‖ = 1 → m.F z ≠ 0

end
end BLP.Params
