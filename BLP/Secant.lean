import BLP.Defs

namespace BLP.Params
noncomputable section
variable (m : Params)

/-- Two minors of the pencil and their divided differences, defined also
on the diagonal. -/
def L (z : ℂ) := (z-1)*(z-m.h)*(z-m.r)-m.D*z^2
def H (z : ℂ) := (m.A*z-m.h)*(z-m.r)
def dL (z w : ℂ) := (w-m.h)*(w-m.r)+(z-1)*(w-m.r)+(z-1)*(z-m.h)-m.D*(w+z)
def dH (z w : ℂ) := m.A*(w-m.r)+(m.A*z-m.h)
def dF (z w : ℂ) :=
  m.dL z w*(w-m.g)*(m.b*w-1) + m.L z*(m.b*w-1+(z-m.g)*m.b)
  - m.k*((w+z)*(w-m.B)*(m.A*w-m.h) + z^2*(m.A*w-m.h) + z^2*(z-m.B)*m.A)

theorem secant_F (z w : ℂ) : (w-z) * m.dF z w = m.F w - m.F z := by
  unfold dF dL L F
  ring

end
end BLP.Params
