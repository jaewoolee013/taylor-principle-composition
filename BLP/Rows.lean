import BLP.Secant
import BLP.Bound

/-! Left polynomial rows for the linearised model. The second identity is
a divided difference *including* its value at a repeated root. -/
namespace BLP.Params
noncomputable section
open Matrix
variable (m : Params)

def row (z : ℂ) : State := ![
  m.k*m.h*(m.L z+m.H z),
  -(1-m.h)*m.g*m.L z,
  -m.k*(1-m.h)*z*m.r*(m.A*z-m.h),
  -m.k*z*m.H z,
  (1-m.h)*z*(m.b*m.L z-m.k*m.H z)]

def drow (z w : ℂ) : State := ![
  m.k*m.h*(m.dL z w+m.dH z w),
  -(1-m.h)*m.g*m.dL z w,
  -m.k*(1-m.h)*m.r*(m.A*(w+z)-m.h),
  -m.k*(m.H z+w*m.dH z w),
  (1-m.h)*(m.b*(m.L z+w*m.dL z w)-m.k*(m.H z+w*m.dH z w))]

private theorem scaled {s t : State} (hs : m.ModelStep s t 0 0 0) :
    (1-m.h)*(s 4-m.g*s 1-m.b*(t 4-m.g*s 4)) = m.k*(m.A*s 3-m.h*s 0) := by
  have e := hs.2.2.2.1
  have hh : 1-(m.h:ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr m.hH).ne'
  rw [add_zero] at e
  unfold A
  push_cast
  field_simp at e
  linear_combination e

set_option maxHeartbeats 4000000 in
theorem row_eq (z : ℂ) {s t : State} (hs : m.ModelStep s t 0 0 0) :
    z * (m.row z ⬝ᵥ s) - m.row z ⬝ᵥ t = (1-m.h)*m.F z*s 4 := by
  have ep := m.scaled hs
  obtain ⟨e0,e1,ei,_,er⟩ := hs
  simp [row, dotProduct, Fin.sum_univ_succ]
  linear_combination (norm := (unfold F L H D B; push_cast; ring))
    -m.k*m.h*(m.L z+m.H z)*e0 + (1-m.h)*m.g*m.L z*e1
    -m.k*z*m.H z*ei + z*m.L z*ep + m.k*(1-m.h)*z^2*(m.A*z-m.h)*er

set_option maxHeartbeats 6000000 in
theorem drow_eq (z w : ℂ) {s t : State} (hs : m.ModelStep s t 0 0 0) :
    w * (m.drow z w ⬝ᵥ s) - m.drow z w ⬝ᵥ t + m.row z ⬝ᵥ s =
      (1-m.h)*m.dF z w*s 4 := by
  have ep := m.scaled hs
  obtain ⟨e0,e1,ei,_,er⟩ := hs
  simp [row, drow, dotProduct, Fin.sum_univ_succ]
  unfold dF
  linear_combination (norm := (unfold L H dL dH D B; push_cast; ring))
    -m.k*m.h*(m.dL z w+m.dH z w)*e0 + (1-m.h)*m.g*m.dL z w*e1
    -m.k*(m.H z+w*m.dH z w)*ei + (m.L z+w*m.dL z w)*ep
    +m.k*(1-m.h)*((w+z)*(m.A*w-m.h)+z^2*m.A)*er

end
end BLP.Params
