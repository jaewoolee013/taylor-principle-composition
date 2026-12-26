import BLP.CircleDefs
import BLP.Forecast
import BLP.Partner
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Resolving the unit circle

The imaginary and real tests in (13) and (14) are reproduced with the
working-paper coefficients. Their joint implication is equivalent to the GTP
plus the two quadratic tests at strictly interior u = 1 − cos t.
-/
namespace BLP.Params
noncomputable section
variable (m : Params)

/-- Left sides in (13), (14). -/
def wpSine (t : ℝ) : ℝ :=
  (1-m.wpA1)*Real.sin (2*t) + (m.wpA4-m.wpA2)*Real.sin t - m.wpA0*Real.sin (3*t)
def wpCosine (t : ℝ) : ℝ :=
  (1+m.wpA1)*Real.cos (2*t) + (m.wpA4+m.wpA2)*Real.cos t + m.wpA0*Real.cos (3*t) + m.wpA3

def WPTest : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 2*Real.pi → m.wpSine t = 0 → 0 < m.wpCosine t

private def phase (t : ℝ) : ℂ := Complex.exp (↑t*Complex.I)

private theorem phase_nat (t : ℝ) (k : ℕ) : phase (k*t) = phase t ^ k := by
  unfold phase
  rw [← Complex.exp_natCast_mul]
  push_cast
  rw [mul_assoc]

private theorem phase_neg (t : ℝ) : phase (-t) = (phase t)⁻¹ := by
  unfold phase
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private theorem circle_expand (t : ℝ) :
    m.circleValue t = m.b * (phase (2*t) + m.wpA4*phase t + m.wpA3 +
      m.wpA2*phase (-t) + m.wpA1*phase (-(2*t)) + m.wpA0*phase (-(3*t))) := by
  have h2 : phase (2*t) = phase t ^ 2 := by simpa using phase_nat t 2
  have h3 : phase (3*t) = phase t ^ 3 := by simpa using phase_nat t 3
  have hb := Complex.ofReal_ne_zero.mpr m.hb.ne'
  have hz : phase t ≠ 0 := Complex.exp_ne_zero _
  have hf := (eq_div_iff hb).mp (m.wpQuintic_eq (phase t))
  change m.F (phase t) / (phase t)^3 = _
  rw [← hf, phase_neg t, phase_neg (2*t), phase_neg (3*t), h2, h3]
  unfold wpQuintic
  field_simp

theorem circle_wp_im (t : ℝ) : (m.circleValue t).im = m.b*m.wpSine t := by
  rw [circle_expand]
  simp only [phase, wpSine, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

theorem circle_wp_re (t : ℝ) : (m.circleValue t).re = m.b*m.wpCosine t := by
  rw [circle_expand]
  simp only [phase, wpCosine, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

private theorem sin_triple (t : ℝ) :
    Real.sin (3*t) = Real.sin t * (4*Real.cos t^2-1) := by
  rw [Real.sin_three_mul]
  linear_combination -4 * Real.sin t * Real.sin_sq_add_cos_sq t

set_option maxHeartbeats 1000000 in
theorem circle_im (t : ℝ) :
    (m.circleValue t).im = Real.sin t * m.J (1-Real.cos t) := by
  rw [circle_wp_im, wpSine, Real.sin_two_mul, sin_triple]
  unfold J S T prodLag pairs C2 q0 cK cD
  linear_combination Real.sin t * m.wpScaled4 - Real.sin t * m.wpScaled2 -
    (2 * Real.sin t * Real.cos t) * m.wpScaled1 - (Real.sin t * (4*Real.cos t^2-1)) * m.wpScaled0

set_option maxHeartbeats 1500000 in
theorem circle_re (t : ℝ) :
    (m.circleValue t).re = m.K (1-Real.cos t) + (1-Real.cos t)*m.J (1-Real.cos t) := by
  rw [circle_wp_re, wpCosine, Real.cos_two_mul, Real.cos_three_mul]
  unfold K J S T prodLag pairs C2 q0 cK cD
  linear_combination Real.cos t * m.wpScaled4 + m.wpScaled3 + Real.cos t * m.wpScaled2 +
    (2 * Real.cos t^2 - 1) * m.wpScaled1 + (4*Real.cos t^3-3*Real.cos t) * m.wpScaled0

/-- The angle π is safe unconditionally. -/
theorem minus_pos : 0 < (m.circleValue Real.pi).re := by
  have he : m.circleValue Real.pi =
      ((2*(1+m.b)*(1+m.h)*(1+m.g)*(1+m.r) +
        m.D*(1+m.g)*(1+m.b) + m.k*(m.A+m.h)*(m.B+1) : ℝ) : ℂ) := by
    rw [circleValue, Complex.exp_pi_mul_I]
    unfold F
    push_cast
    norm_num
    ring
  rw [he, Complex.ofReal_re]
  have hb := m.hb
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have hp := m.hp
  have hk := m.hk
  have hy := m.hy
  have hv := m.hv
  have hn := sub_pos.mpr m.hH
  have hn' := sub_pos.mpr m.hR
  unfold D A B
  positivity

theorem plus_eq : m.circleValue 0 = m.F 1 := by
  simp [circleValue]

theorem plus_pos (h : m.GTP) : 0 < (m.circleValue 0).re := by
  rw [plus_eq]
  exact m.gtp_iff.mp h

theorem pass_positive (h : m.GTP) (hp : m.Pass) (t : ℝ)
    (ht : (m.circleValue t).im = 0) : 0 < (m.circleValue t).re := by
  rcases (Real.cos_le_one t).eq_or_lt with hc | hc
  · have h0 := m.plus_pos h
    rw [circle_re, Real.cos_zero] at h0
    rwa [circle_re, hc]
  rcases (Real.neg_one_le_cos t).eq_or_lt with hl | hl
  · have hpi := m.minus_pos
    rwa [circle_re, Real.cos_pi, hl, ← circle_re] at hpi
  have hs : Real.sin t ≠ 0 := by
    intro hz
    have hg := Real.sin_sq_add_cos_sq t
    rw [hz] at hg
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hl)]
  rw [circle_im] at ht
  have hj := (mul_eq_zero.mp ht).resolve_left hs
  rw [circle_re, hj, mul_zero, add_zero]
  exact hp _ (sub_pos.mpr hc) (by linarith) hj

/-- The pass test excludes every unit-circle root. -/
theorem pass_clear (h : m.GTP) (hp : m.Pass) : m.Clear := by
  intro z hz hf
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at he
  have hr : m.circleValue z.arg = 0 := by
    rw [circleValue, he, hf, zero_div]
  have hpos := m.pass_positive h hp z.arg (by rw [hr, Complex.zero_im])
  rw [hr, Complex.zero_re] at hpos
  exact (lt_irrefl _) hpos

/-- The displayed angular criterion (13) ⇒ (14), including its entire
quantified interval, is exactly the pair of conditions used here. -/
theorem wpTest_iff : m.WPTest ↔ m.GTP ∧ m.Pass := by
  constructor
  · intro hw
    have hr (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2*Real.pi)
        (hs : (m.circleValue t).im = 0) : 0 < (m.circleValue t).re := by
      rw [circle_wp_re]
      rw [circle_wp_im] at hs
      exact mul_pos m.hb (hw t ht ht' ((mul_eq_zero.mp hs).resolve_left m.hb.ne'))
    constructor
    · rw [gtp_iff, ← plus_eq]
      exact hr 0 le_rfl (by positivity) (by simp [circle_im])
    · intro u hu hu' hj
      let t := Real.arccos (1-u)
      have hc : 1 - Real.cos t = u := by
        rw [show Real.cos t = 1-u from Real.cos_arccos (by linarith) (by linarith)]
        ring
      have hs : (m.circleValue t).im = 0 := by rw [circle_im, hc, hj, mul_zero]
      have ht' : t ≤ 2*Real.pi := (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])
      have hp := hr t (Real.arccos_nonneg _) ht' hs
      rwa [circle_re, hc, hj, mul_zero, add_zero] at hp
  · rintro ⟨h,hp⟩ t _ _ hs
    have hv := m.pass_positive h hp t (by rw [circle_wp_im, hs, mul_zero])
    rw [circle_wp_re] at hv
    exact pos_of_mul_pos_right hv m.hb.le

/-- On the strict GTP side the only possible unit roots correspond to
common *interior* zeros of the two quadratics, in both directions. -/
theorem unit_root_iff (h : m.GTP) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ m.F z = 0) ↔
    ∃ u : ℝ, 0 < u ∧ u < 2 ∧ m.J u = 0 ∧ m.K u = 0 := by
  constructor
  · rintro ⟨z,hz,hf⟩
    have he := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at he
    have hr : m.circleValue z.arg = 0 := by rw [circleValue, he, hf, zero_div]
    have him := m.circle_im z.arg
    have hre := m.circle_re z.arg
    rw [hr, Complex.zero_im] at him
    rw [hr, Complex.zero_re] at hre
    rcases (Real.cos_le_one z.arg).eq_or_lt with hc | hc
    · have h0 := m.plus_pos h
      rw [circle_re, Real.cos_zero] at h0
      rw [hc] at hre
      exact absurd hre (ne_of_lt h0)
    rcases (Real.neg_one_le_cos z.arg).eq_or_lt with hl | hl
    · have hpi := m.minus_pos
      rw [circle_re, Real.cos_pi, hl] at hpi
      exact absurd hre (ne_of_lt hpi)
    have hs : Real.sin z.arg ≠ 0 := by
      intro heq
      have he' := Real.sin_sq_add_cos_sq z.arg
      rw [heq] at he'
      nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hl)]
    have hj := (mul_eq_zero.mp him.symm).resolve_left hs
    rw [hj, mul_zero, add_zero] at hre
    exact ⟨_, sub_pos.mpr hc, by linarith, hj, hre.symm⟩
  · rintro ⟨u,hu,hu',hj,hk⟩
    let t := Real.arccos (1-u)
    have hc : 1 - Real.cos t = u := by
      rw [show Real.cos t = 1-u from Real.cos_arccos (by linarith) (by linarith)]
      ring
    have he : m.circleValue t = 0 := by
      apply Complex.ext
      · rw [circle_re, hc, hk, hj, mul_zero, add_zero, Complex.zero_re]
      · rw [circle_im, hc, hj, mul_zero, Complex.zero_im]
    unfold circleValue at he
    exact ⟨_, Complex.norm_exp_ofReal_mul_I t,
      (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ (Complex.exp_ne_zero _))⟩

end
end BLP.Params
