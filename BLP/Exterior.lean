import BLP.Cayley
import BLP.Hurwitz

/-! From the Cayley obstruction to a strictly expanding mode. -/
namespace BLP.Params
noncomputable section
open Polynomial
variable (m : Params)

def cayleyPoly : ℝ[X] :=
  C m.q0 + C m.q1 * X + C m.q2 * X^2 + C m.q3 * X^3 + C m.q4 * X^4 + C m.q5 * X^5

theorem cayley_eval (s : ℂ) : aeval s m.cayleyPoly = m.Q s := by
  simp [cayleyPoly, Q]

theorem right_zero (h : m.GTP) : ∃ s : ℂ, 0 < s.re ∧ m.Q s = 0 := by
  by_contra! hf
  have hQ (s : ℂ) (he : aeval s m.cayleyPoly = 0) : s.re ≤ 0 := by
    rw [cayley_eval] at he
    exact le_of_not_gt (fun ht => hf s ht he)
  have hp : 0 < m.cayleyPoly.coeff 0 := by
    simpa [cayleyPoly] using m.q0_pos h
  obtain ⟨h2,h3⟩ := closed_left m.cayleyPoly hp hQ
  simp [cayleyPoly, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow] at h2 h3
  exact m.obstruction h h2 h3

theorem cayley_expands (s : ℂ) (hs : 0 < s.re) (hne : s ≠ 1) :
    1 < ‖(1+s)/(1-s)‖ := by
  rw [norm_div, one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))]
  have hsq : ‖1-s‖^2 < ‖1+s‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- At least one root is strictly outside, including in boundary cases. -/
theorem exterior (h : m.GTP) : ∃ z : ℂ, 1 < ‖z‖ ∧ m.F z = 0 := by
  obtain ⟨s,hs,he⟩ := m.right_zero h
  have hne : s ≠ 1 := fun e => m.Q_one (e ▸ he)
  refine ⟨_, cayley_expands s hs hne, ?_⟩
  rw [m.Q_eq s hne] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))

end
end BLP.Params
