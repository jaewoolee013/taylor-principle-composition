import BLP.Model

/-!
# The scalar forecast equation in Dallas Fed Working Paper 152

All forecast horizons in a single path are evaluated at the same information
date. In the paper's equation (4), date 0 is t−1; Y 0 is then Y_{t−2}, Y 1 is
Y_{t−1}, and Y 5 is E_{t−1} Y_{t+3}. The shock levels start at t−1.
-/
namespace BLP.Params
noncomputable section

variable (m : BLP.Params)

/- Literal coefficients printed on pp. 4–5 of the 2013 working paper. -/
def wpA4 : ℝ := -(1 + m.b⁻¹ + (m.h+m.g+m.r) +
    (1-m.h)*m.k*m.b⁻¹*((m.v+1/(1-m.h))+(1-m.r)*m.y*m.k⁻¹*m.b))
def wpA3 : ℝ := m.b⁻¹ + (m.h+m.g+m.r)*(1+m.b⁻¹) +
    (m.h*m.g+m.h*m.r+m.g*m.r) +
    (1-m.h)*(1-m.r)*m.k*m.b⁻¹*(m.p*(m.v+1/(1-m.h)) + (1+m.b*m.g)*m.y*m.k⁻¹ +
      m.r/(1-m.r)*(m.v+1/(1-m.h)) + 1/(1-m.r)*(m.h/(1-m.h)))
def wpA2 : ℝ := -((m.h+m.g+m.r)*m.b⁻¹ +
    (m.h*m.g+m.h*m.r+m.g*m.r)*(1+m.b⁻¹) + m.h*m.g*m.r +
    (1-m.h)*(1-m.r)*m.k*m.b⁻¹*
      (m.p*(m.h/(1-m.h))+m.y*m.k⁻¹*m.g + m.r/(1-m.r)*(m.h/(1-m.h))))
def wpA1 : ℝ := m.h*m.g*m.b⁻¹ + m.r*m.b⁻¹*(m.h+m.g+m.h*m.g+m.b*m.h*m.g)
def wpA0 : ℝ := -(m.h*m.g*m.r*m.b⁻¹)

/-- The monic polynomial in equation (5). -/
def wpQuintic (z : ℂ) : ℂ :=
  z^5 + m.wpA4*z^4 + m.wpA3*z^3 + m.wpA2*z^2 + m.wpA1*z + m.wpA0

lemma wpScaled4 :
    m.b*m.wpA4 = -(m.b+1+m.b*(m.h+m.g+m.r)+m.k*m.A+m.b*m.D) := by
  have hb := m.hb.ne'
  have hk := m.hk.ne'
  have hh := (sub_pos.mpr m.hH).ne'
  unfold wpA4 A D
  field_simp
  ring

lemma wpScaled3 :
    m.b*m.wpA3 = 1+(1+m.b)*(m.h+m.g+m.r)+m.b*(m.h*m.g+m.h*m.r+m.g*m.r) +
      m.k*(m.A*m.B+m.h)+(1+m.b*m.g)*m.D := by
  have hb := m.hb.ne'
  have hk := m.hk.ne'
  have hh := (sub_pos.mpr m.hH).ne'
  have hr := (sub_pos.mpr m.hR).ne'
  unfold wpA3 A D B
  field_simp
  ring

lemma wpScaled2 :
    m.b*m.wpA2 = -((m.h+m.g+m.r)+(1+m.b)*(m.h*m.g+m.h*m.r+m.g*m.r)+
      m.b*m.h*m.g*m.r+m.k*m.h*m.B+m.g*m.D) := by
  have hb := m.hb.ne'
  have hk := m.hk.ne'
  have hh := (sub_pos.mpr m.hH).ne'
  have hr := (sub_pos.mpr m.hR).ne'
  unfold wpA2 D B
  field_simp
  ring

lemma wpScaled1 :
    m.b*m.wpA1 = m.h*m.g+m.r*(m.h+m.g+m.h*m.g+m.b*m.h*m.g) := by
  have hb := m.hb.ne'
  unfold wpA1
  field_simp

lemma wpScaled0 : m.b*m.wpA0 = -(m.h*m.g*m.r) := by
  have hb := m.hb.ne'
  unfold wpA0
  field_simp

/-- Appendix B.1, p. 18, omits a factor β⁻¹ in the constant term. The two
printed constants disagree throughout the paper's open parameter domain. -/
theorem wpA0_lt_appendix : m.wpA0 < -(m.h*m.g*m.r) := by
  have hprod := mul_pos (mul_pos m.hh m.hg) m.hr
  unfold wpA0
  rw [neg_lt_neg_iff, ← div_eq_mul_inv, lt_div_iff₀ m.hb]
  exact mul_lt_of_lt_one_right hprod m.hB

/-- Left side of (4) with a fixed information date. -/
def wpOutput (Y : ℕ → ℂ) : ℂ :=
  Y 5 + m.wpA4*Y 4 + m.wpA3*Y 3 + m.wpA2*Y 2 + m.wpA1*Y 1 + m.wpA0*Y 0

/-- (L⁻¹−1)(L⁻¹−η) applied to a forecast sequence. -/
private def habit (Y : ℕ → ℂ) (i : ℕ) : ℂ :=
  (Y (i+2) - m.h*Y (i+1)) - (Y (i+1) - m.h*Y i)

/-- First eliminate the policy rate. -/
private def reduced (Y : ℕ → ℂ) (i : ℕ) : ℂ :=
  m.habit Y (i+1) - m.r*m.habit Y i - m.D*Y (i+2)

/-- The Phillips operator (L⁻¹−γ)(1−βL⁻¹). -/
private def phillips (P : ℕ → ℂ) (i : ℕ) : ℂ :=
  (P (i+1) - m.g*P i) - m.b*(P (i+2) - m.g*P (i+1))

private def slope (Y : ℕ → ℂ) (i : ℕ) : ℂ := m.A*Y (i+1)-m.h*Y i

set_option maxHeartbeats 800000 in
private theorem transformed (Y : ℕ → ℂ) :
    m.b*m.wpOutput Y = -m.phillips (m.reduced Y) 0 -
        m.k*(m.slope Y 3 - m.B*m.slope Y 2) := by
  have h4 := congrArg Complex.ofReal m.wpScaled4
  have h3 := congrArg Complex.ofReal m.wpScaled3
  have h2 := congrArg Complex.ofReal m.wpScaled2
  have h1 := congrArg Complex.ofReal m.wpScaled1
  have h0 := congrArg Complex.ofReal m.wpScaled0
  push_cast at h4 h3 h2 h1 h0
  unfold wpOutput phillips reduced habit slope
  norm_num
  linear_combination Y 4 * h4 + Y 3 * h3 + Y 2 * h2 + Y 1 * h1 + Y 0 * h0

/-- Equation (5), with the literal WP coefficients, is the monic version of F. -/
theorem wpQuintic_eq (z : ℂ) : m.wpQuintic z = m.F z / m.b := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr m.hb.ne'), mul_comm]
  have hq : m.wpQuintic z = m.wpOutput (fun n => z^n) := by
    simp [wpQuintic, wpOutput]
  rw [hq, transformed]
  unfold F phillips reduced habit slope
  norm_num
  ring

theorem transition_eq_wp (z : ℂ) : m.transition.charpoly.eval z = m.wpQuintic z := by
  rw [transition_charpoly, wpQuintic_eq]

/-- A single path of forecasts of the three economic variables, stacked as
in ModelStep. Index 0 is the observed lag for the three endogenous series. -/
def stack (Y P R : ℕ → ℂ) (i : ℕ) : State :=
  ![Y i, P i, R i, Y (i+1), P (i+1)]

def FixedForecast (Y P R d u e : ℕ → ℂ) : Prop :=
  ∀ i, m.ModelStep (stack Y P R i) (stack Y P R (i+1)) (d i) (u i) (e i)

variable {m} {Y P R d u e : ℕ → ℂ}

private lemma eliminate_rate (H : m.FixedForecast Y P R d u e) (i : ℕ) :
    m.reduced Y i + (1-m.h)*(P (i+3) - m.B*P (i+2)) =
      -(d (i+1) - m.r*d i - (1-m.h)*e (i+1)) := by
  obtain ⟨_,_,his,_,_⟩ := H i
  obtain ⟨_,_,his',_,hr⟩ := H (i+1)
  simp [stack] at his his' hr
  unfold reduced habit D B
  push_cast
  linear_combination -his' + (m.r : ℂ)*his + (1-m.h)*hr

private lemma eliminate_inflation (H : m.FixedForecast Y P R d u e) (i : ℕ) :
    (1-m.h)*(m.phillips P i - u i) = m.k*m.slope Y i := by
  obtain ⟨_,_,_,hpc,_⟩ := H i
  simp [stack] at hpc
  have hh : 1 - (m.h : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr m.hH).ne'
  unfold phillips slope A
  push_cast
  rw [hpc]
  field_simp
  ring

/-- General version of (4) before imposing AR(1) and a zero forecast for
future policy innovations. This is a necessary equation on the output path. -/
theorem FixedForecast.unrestricted (H : m.FixedForecast Y P R d u e) :
    m.b*m.wpOutput Y =
      m.phillips (fun i => d (i+1) - m.r*d i - (1-m.h)*e (i+1)) 0 +
      (1-m.h)*(u 3 - m.B*u 2) := by
  rw [transformed]
  have h0 := eliminate_rate H 0
  have h1 := eliminate_rate H 1
  have h2 := eliminate_rate H 2
  have p2 := eliminate_inflation H 2
  have p3 := eliminate_inflation H 3
  unfold phillips at *
  norm_num at h0 h1 h2 p2 p3 ⊢
  linear_combination (m.g : ℂ)*h0 - (1+(m.b : ℂ)*m.g)*h1 +
    (m.b : ℂ)*h2 + p3 - (m.B : ℂ)*p2

/-- Right side of (4); d₀,u₀ are the shock levels at the information date. -/
def wpForcing (m : BLP.Params) (rd ru d₀ u₀ : ℂ) : ℂ :=
  (m.b : ℂ)⁻¹ * (rd-m.r)*(rd-m.g)*(1-m.b*rd)*d₀ -
    (m.b : ℂ)⁻¹*((1-m.r)*m.p+m.r-ru)*(1-m.h)*ru^2*u₀

/-- The paper's equation (4). Only the next three horizons of the shocks
enter the result. The current policy innovation is unrestricted. -/
theorem FixedForecast.equation4 (H : m.FixedForecast Y P R d u e)
    (rd ru : ℂ) (hd : ∀ i, d (i+1) = rd*d i) (hu : ∀ i, u (i+1) = ru*u i)
    (he : ∀ i, e (i+1) = 0) :
    m.wpOutput Y = m.wpForcing rd ru (d 0) (u 0) := by
  have hb := Complex.ofReal_ne_zero.mpr m.hb.ne'
  apply mul_left_cancel₀ hb
  rw [H.unrestricted]
  unfold phillips wpForcing B
  simp only [hd,hu,he]
  push_cast
  field_simp
  ring

end
end BLP.Params
