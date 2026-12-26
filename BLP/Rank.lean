import BLP.Secant
import Mathlib.Tactic.LinearCombination

/-! A global rank certificate. The same two-row minor covers complex pairs,
distinct real roots and coalescence. There is no inverse of a jump block
assumed anywhere. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

def minorValue (P S : ℝ) : ℝ :=
  (P - m.r*S + m.r^2) * ((m.A-m.h)*(P-m.h)+m.h*(P+1-S)) +
  m.D*((m.h+m.A*m.r)*P - m.h*m.r*S)

theorem minor_pos (P S : ℝ) (hp : 1 < P) (hs : S ≤ P+1) : 0 < m.minorValue P S := by
  have hh := m.hh
  have hr := m.hr
  have ha : 1 < m.A := by
    unfold A
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr m.hH) m.hv)
  have ah := sub_pos.mpr (m.hH.trans ha)
  have ph := sub_pos.mpr (m.hH.trans hp)
  have pr := sub_pos.mpr (m.hR.trans hp)
  have gr := sub_pos.mpr m.hR
  have non := sub_nonneg.mpr hs
  have hd : 0 ≤ m.D := mul_nonneg
    (mul_nonneg (sub_pos.mpr m.hH).le gr.le) m.hy
  have hp' := one_pos.trans hp
  have hm : 0 ≤ 2*P-S := by linarith
  unfold minorValue
  rw [show P-m.r*S+m.r^2 = (1-m.r)*(P-m.r)+m.r*(P+1-S) by ring,
    show (m.h+m.A*m.r)*P - m.h*m.r*S =
      (m.h*(1-m.r)+m.r*(m.A-m.h))*P + m.h*m.r*(2*P-S) by ring]
  positivity

theorem minor_identity (z w : ℂ) (P S : ℝ) (hp : z*w = P) (hs : z+w = S) :
    m.dL z w*m.H z - m.L z*m.dH z w = (m.minorValue P S : ℂ) := by
  unfold minorValue dL H L dH
  push_cast
  rw [← hp, ← hs]
  ring

/-- For a conjugate pair, or for two positive real expanding roots. -/
theorem rank_ne (z w : ℂ) (hz : 1 < ‖z‖)
    (hw : w = (starRingEnd ℂ) z ∨ (∃ x y : ℝ, 1 < x ∧ 1 < y ∧ z = x ∧ w = y)) :
    m.dL z w*m.H z - m.L z*m.dH z w ≠ 0 := by
  rcases hw with rfl | ⟨x,y,hx,hy,rfl,rfl⟩
  · have hP : 1 < ‖z‖^2 := by nlinarith
    have hS : 2*z.re ≤ ‖z‖^2+1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (z.re-1), sq_nonneg z.im]
    rw [m.minor_identity _ _ _ _ ((Complex.mul_conj' z).trans (Complex.ofReal_pow _ 2).symm) (Complex.add_conj z)]
    exact Complex.ofReal_ne_zero.mpr (m.minor_pos _ _ hP hS).ne'
  · have hP : 1 < x*y := by nlinarith
    have hS : x+y ≤ x*y+1 := by nlinarith
    rw [m.minor_identity _ _ _ _ (Complex.ofReal_mul x y).symm (Complex.ofReal_add x y).symm]
    exact Complex.ofReal_ne_zero.mpr (m.minor_pos _ _ hP hS).ne'

end
end BLP.Params
