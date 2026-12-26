import BLP.Secant
import BLP.Cayley
import Mathlib.Topology.Order.IntermediateValue

/-!
# A second exterior zero, allowing coincidence

A nonreal zero admits its conjugate. For a real exterior zero x, consider
the reciprocal quartic t⁴ dF(x,1/t). Its values at 0 and 1 have opposite
signs. This argument allows w = x, in which case the divided difference
certifies the extra multiplicity and gives a generalized mode.
-/

namespace BLP.Params
noncomputable section
variable (m : BLP.Params)

private def realF (x : ℝ) : ℝ :=
  (x-1)*(m.b*x-1)*(x-m.h)*(x-m.g)*(x-m.r) +
  m.D*x^2*(x-m.g)*(1-m.b*x) + m.k*x^2*(m.A*x-m.h)*(m.B-x)

private theorem realF_cast (x : ℝ) : m.F x = (m.realF x : ℂ) := by
  unfold F realF
  push_cast
  rfl

theorem F_at_one : m.F 1 = (m.q0 : ℂ) := by
  unfold F q0 cD cK
  push_cast
  ring

theorem gtp_iff : m.GTP ↔ 0 < (m.F 1).re := by
  rw [F_at_one, Complex.ofReal_re]
  refine ⟨m.q0_pos, ?_⟩
  intro h
  have hd : 0 < m.k*(m.v+1) := mul_pos m.hk (add_pos m.hv one_pos)
  rw [show m.q0 = (1-m.h)*(1-m.r)*((1-m.g)*(1-m.b)*m.y-(1-m.p)*(m.k*(m.v+1))) by
    unfold q0 cD cK A B D
    ring] at h
  have hg := pos_of_mul_pos_right h
    (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hR)).le
  have ht : 1-m.p < (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
    exact sub_pos.mp hg
  unfold GTP
  linarith only [ht]

private theorem realF_neg {x : ℝ} (hx : x ≤ 0) : m.realF x < 0 := by
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have hb := m.hb
  have hk := m.hk
  have h₁ := sub_pos.mpr m.hH
  have h₂ := sub_pos.mpr m.hR
  have hp := m.hp
  have hy := m.hy
  have hv := m.hv
  have hD : 0 ≤ m.D := by unfold D; positivity
  have hA : 0 < m.A := by unfold A; positivity
  have hB : 0 < m.B := by unfold B; positivity
  have hbx := mul_nonpos_of_nonneg_of_nonpos hb.le hx
  have hax := mul_nonpos_of_nonneg_of_nonpos hA.le hx
  have ht : 0 < (1-x)*(1-m.b*x)*(m.h-x)*(m.g-x)*(m.r-x) := by
    exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by linarith)
  have hu : 0 ≤ m.D*x^2*(m.g-x)*(1-m.b*x) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hD (sq_nonneg _)) (by linarith)) (by linarith)
  have hw : 0 ≤ m.k*x^2*(m.h-m.A*x)*(m.B-x) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hk.le (sq_nonneg _)) (by linarith)) (by linarith)
  unfold realF
  linarith only [ht,hu,hw]

private def reciprocal (x t : ℝ) : ℝ :=
  ((1-m.h*t)*(1-m.r*t)+(x-1)*(1-m.r*t)*t+(x-1)*(x-m.h)*t^2-m.D*(1+x*t)*t) *
    (1-m.g*t)*(m.b-t) +
  ((x-1)*(x-m.h)*(x-m.r)-m.D*x^2)*(m.b-t+(x-m.g)*m.b*t)*t^3 -
  m.k*((1+x*t)*(1-m.B*t)*(m.A-m.h*t)*t + x^2*(m.A-m.h*t)*t^3 +
    x^2*(x-m.B)*m.A*t^4)

set_option maxHeartbeats 2000000 in
private theorem reciprocal_eq (x t : ℝ) (ht : 0 < t) :
    (m.reciprocal x t : ℂ) = (t : ℂ)^4 * m.dF x ((1/t : ℝ) : ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold reciprocal dF dL L
  push_cast
  field_simp

private theorem reciprocal_one (h : m.GTP) {x : ℝ} (hx : 1 < x)
    (hf : m.F x = 0) : m.reciprocal x 1 < 0 := by
  have hq := m.reciprocal_eq x 1 one_pos
  simp only [one_div, inv_one, Complex.ofReal_one, one_pow, one_mul] at hq
  have ht := m.secant_F x 1
  rw [← hq, hf, sub_zero, m.F_at_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at ht
  by_contra! hnn
  have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hnn
  exact (m.q0_pos h).not_ge (ht ▸ hle)

private theorem real_partner (h : m.GTP) (x : ℝ) (hx : 1 < x) (hf : m.F x = 0) :
    ∃ y : ℝ, 1 < y ∧ m.F y = 0 ∧ m.dF x y = 0 := by
  have hc : Continuous (m.reciprocal x) := by unfold reciprocal; fun_prop
  have hp : 0 < m.reciprocal x 0 := by simpa [reciprocal] using m.hb
  obtain ⟨t, ⟨ht,ht'⟩, hzero⟩ := intermediate_value_Ioo' (zero_le_one : (0:ℝ) ≤ 1)
    hc.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨m.reciprocal_one h hx hf, hp⟩)
  have hq := m.reciprocal_eq x t ht
  rw [hzero, Complex.ofReal_zero] at hq
  have hd := (mul_eq_zero.mp hq.symm).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hw := m.secant_F x ((1/t : ℝ) : ℂ)
  rw [hd, mul_zero, hf, sub_zero] at hw
  exact ⟨1/t, one_lt_one_div ht ht', hw.symm, hd⟩

theorem partner (h : m.GTP) (z : ℂ) (hz : 1 < ‖z‖) (hf : m.F z = 0) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ m.F w = 0 ∧ m.dF z w = 0 ∧
      (w = (starRingEnd ℂ) z ∨ (∃ x y : ℝ, 1 < x ∧ 1 < y ∧ z = x ∧ w = y)) := by
  by_cases he : (starRingEnd ℂ) z = z
  · obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp he
    have hpos : 0 < x := by
      by_contra! hle
      rw [m.realF_cast, Complex.ofReal_eq_zero] at hf
      exact (m.realF_neg hle).ne hf
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hz
    obtain ⟨y,hy,hf',hd⟩ := m.real_partner h x hz hf
    refine ⟨y, ?_, hf', hd, Or.inr ⟨x,y,hz,hy,rfl,rfl⟩⟩
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans one_pos hy)]
  · have hw : m.F ((starRingEnd ℂ) z) = 0 := by
      have hc := congrArg (starRingEnd ℂ) hf
      simpa only [F, map_add, map_sub, map_mul, map_one, map_pow, map_zero,
        Complex.conj_ofReal] using hc
    refine ⟨(starRingEnd ℂ) z, by rwa [Complex.norm_conj], hw, ?_, Or.inl rfl⟩
    have hs := m.secant_F z ((starRingEnd ℂ) z)
    rw [hf, hw, sub_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr he)

end
end BLP.Params
