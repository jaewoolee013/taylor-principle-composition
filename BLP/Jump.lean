import BLP.Rows
import BLP.Rank

/-! Uniqueness from an expanding pair, including multiplicity two. -/
namespace BLP.Params
noncomputable section
open Matrix

private theorem solve_two {a b c d x y : ℂ} (h : a*d-b*c ≠ 0)
    (h1 : a*x+b*y = 0) (h2 : c*x+d*y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*x = 0 by
      linear_combination d*h1 - b*h2)).resolve_left h
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by
      linear_combination a*h2 - c*h1)).resolve_left h

variable (m : Params)

theorem jump_minor (z w : ℂ) :
    m.row z 3 * m.drow z w 4 - m.row z 4 * m.drow z w 3 =
      -m.k*(1-m.h)*m.b*z*w*(m.dL z w*m.H z - m.L z*m.dH z w) := by
  simp [row,drow]
  ring

/-- No rank hypothesis. The certificate uses the pencil itself. -/
theorem unique_of_pair (z w : ℂ) (hz : 1 < ‖z‖) (hw : 1 < ‖w‖)
    (hf : m.F z = 0) (hd : m.dF z w = 0)
    (hc : w = (starRingEnd ℂ) z ∨ (∃ x y : ℝ, 1 < x ∧ 1 < y ∧ z = x ∧ w = y)) :
    m.JumpUnique := by
  intro x hx he h0 h1 h2
  have hr : ∀ n, m.row z ⬝ᵥ x n = 0 := by
    apply vanishes hx _ z hz
    intro n
    have e := m.row_eq z (he n)
    rw [hf,mul_zero,zero_mul] at e
    exact (sub_eq_zero.mp e).symm
  have ht : ∀ n, m.drow z w ⬝ᵥ x n = 0 := by
    apply vanishes hx _ w hw
    intro n
    have e := m.drow_eq z w (he n)
    rw [hd,mul_zero,zero_mul,hr,add_zero] at e
    exact (sub_eq_zero.mp e).symm
  have hdet : m.row z 3 * m.drow z w 4 - m.row z 4 * m.drow z w 3 ≠ 0 := by
    rw [jump_minor]
    have hk := Complex.ofReal_ne_zero.mpr m.hk.ne'
    have hb := Complex.ofReal_ne_zero.mpr m.hb.ne'
    have hh : 1-(m.h:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr m.hH).ne'
    have ez := norm_pos_iff.mp (one_pos.trans hz)
    have ew := norm_pos_iff.mp (one_pos.trans hw)
    exact mul_ne_zero (by repeat' first | apply mul_ne_zero | apply neg_ne_zero.mpr | assumption)
      (m.rank_ne z w hz hc)
  apply solve_two hdet
  · simpa [dotProduct,Fin.sum_univ_succ,h0,h1,h2] using hr 0
  · simpa [dotProduct,Fin.sum_univ_succ,h0,h1,h2] using ht 0

end
end BLP.Params
