import BLP.Defs

/-!
# A closed-disk obstruction under the generalized Taylor principle

The Cayley variable is s = (z-1)/(z+1). The two inequalities for q₂ and
q₁ q₂ − q₀ q₃ would both be necessary if all the roots lay in the closed
left half-plane. In this model the first one forces the second to fail.
-/

namespace BLP.Params
noncomputable section
variable (m : BLP.Params)

def cE : ℝ := (1+m.h)/(1-m.h)
def cG : ℝ := (1+m.g)/(1-m.g)
def cR : ℝ := (1+m.r)/(1-m.r)
def cB : ℝ := (1+m.b)/(1-m.b)
def cV : ℝ := (m.A+m.h)/(m.A-m.h)
def cA : ℝ := 2*(1-m.h)*(1-m.g)*(1-m.r)*(1-m.b)
def cD : ℝ := m.D*(1-m.b)*(1-m.g)
def cK : ℝ := m.k*(m.A-m.h)
def cS : ℝ := m.cE + m.cG + m.cR
def cJ : ℝ := m.cE*m.cG + m.cE*m.cR + m.cG*m.cR

def q0 : ℝ := m.cD + m.cK*(m.B-1)
def q1 : ℝ := -m.cA + m.cD*(1+m.cG-m.cB) + m.cK*((m.B-1)*m.cV-2)
def q2 : ℝ := m.cA*(m.cB-m.cS) - m.cD*((m.cB-1)*m.cG+m.cB+1) -
  2*m.cK*(m.cV+m.B)
def q3 : ℝ := m.cA*(m.cB*m.cS-m.cJ) + m.cD*(-m.cB*m.cG-m.cG+m.cB-1) +
  m.cK*(2-2*m.B*m.cV)
def q4 : ℝ := m.cA*(m.cB*m.cJ-m.cE*m.cG*m.cR) +
  m.cD*(m.cB*m.cG-m.cG+m.cB) + m.cK*(2*m.cV+m.B+1)
def q5 : ℝ := m.cA*m.cB*m.cE*m.cG*m.cR + m.cD*m.cB*m.cG + m.cK*(m.B+1)*m.cV

def Q (s : ℂ) : ℂ :=
  (m.q0 : ℂ) + m.q1*s + m.q2*s^2 + m.q3*s^3 + m.q4*s^4 + m.q5*s^5

private theorem gapA : 1 < m.A := by
  unfold A
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr m.hH) m.hv)

private theorem gapAh : 0 < m.A-m.h :=
  sub_pos.mpr (lt_trans m.hH m.gapA)

private theorem posB : 0 < m.B := by
  unfold B
  exact add_pos_of_pos_of_nonneg m.hr (mul_nonneg (sub_pos.mpr m.hR).le m.hp)

private theorem gtRatio {x : ℝ} (hp : 0 < x) (hu : x < 1) : 1 < (1+x)/(1-x) := by
  rw [lt_div_iff₀ (sub_pos.mpr hu)]
  linarith

private theorem gtE : 1 < m.cE := gtRatio m.hh m.hH
private theorem gtG : 1 < m.cG := gtRatio m.hg m.hG
private theorem gtR : 1 < m.cR := gtRatio m.hr m.hR
private theorem gtB : 1 < m.cB := gtRatio m.hb m.hB

private theorem gtV : 1 < m.cV := by
  unfold cV
  rw [lt_div_iff₀ m.gapAh]
  linarith [m.hh]

private theorem ltVE : m.cV < m.cE := by
  unfold cV cE
  rw [div_lt_div_iff₀ m.gapAh (sub_pos.mpr m.hH)]
  linarith only [mul_pos m.hh (sub_pos.mpr m.gapA)]

private theorem cA_pos : 0 < m.cA := by
  unfold cA
  have e := sub_pos.mpr m.hH
  have g := sub_pos.mpr m.hG
  have r := sub_pos.mpr m.hR
  have b := sub_pos.mpr m.hB
  positivity

private theorem cD_nn : 0 ≤ m.cD := by
  unfold cD D
  have e := sub_pos.mpr m.hH
  have g := sub_pos.mpr m.hG
  have r := sub_pos.mpr m.hR
  have b := sub_pos.mpr m.hB
  have y := m.hy
  positivity

private theorem cK_pos : 0 < m.cK := mul_pos m.hk m.gapAh

theorem q0_pos (h : m.GTP) : 0 < m.q0 := by
  unfold GTP at h
  have h₁ : 1-m.p < (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y := by linarith
  have hd : 0 < m.k*(m.v+1) := mul_pos m.hk (add_pos m.hv one_pos)
  rw [div_mul_eq_mul_div, lt_div_iff₀ hd] at h₁
  rw [show m.q0 = (1-m.h)*(1-m.r)*((1-m.g)*(1-m.b)*m.y-(1-m.p)*(m.k*(m.v+1))) by
    unfold q0 cD cK A B D
    ring]
  exact mul_pos (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hR)) (sub_pos.mpr h₁)

theorem q5_pos : 0 < m.q5 := by
  have a := m.cA_pos
  have b := lt_trans one_pos m.gtB
  have e := lt_trans one_pos m.gtE
  have g := lt_trans one_pos m.gtG
  have r := lt_trans one_pos m.gtR
  have v := lt_trans one_pos m.gtV
  have d := m.cD_nn
  have k := m.cK_pos
  have t := m.posB
  unfold q5
  positivity

private theorem cS_lt (h₂ : 0 ≤ m.q2) : m.cS < m.cB := by
  have ha := m.cA_pos
  have hd := m.cD_nn
  have hk := m.cK_pos
  have hb := lt_trans one_pos m.gtB
  have hg := lt_trans one_pos m.gtG
  have hv := lt_trans one_pos m.gtV
  have ht := m.posB
  have hbm := sub_pos.mpr m.gtB
  have hD : 0 ≤ m.cD*((m.cB-1)*m.cG+m.cB+1) := by positivity
  have hK : 0 < 2*m.cK*(m.cV+m.B) := by positivity
  by_contra! hle
  have hA := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hle)
  unfold q2 at h₂
  linarith only [h₂, hA, hD, hK]

private theorem q1_lt (hlt : m.cS < m.cB) : m.q1 < m.cV*m.q0 := by
  have hneg : 1+m.cG-m.cB-m.cV < 0 := by
    unfold cS at hlt
    linarith only [hlt, m.gtE, m.gtR, m.gtV]
  have hD := mul_nonpos_of_nonneg_of_nonpos m.cD_nn hneg.le
  unfold q1 q0
  linarith only [hD, m.cA_pos, m.cK_pos]

private theorem q3_gt (hlt : m.cS < m.cB) : m.cV*m.q2 < m.q3 := by
  have ha := m.cA_pos
  have hd := m.cD_nn
  have hk := m.cK_pos
  have hb := lt_trans one_pos m.gtB
  have he := lt_trans one_pos m.gtE
  have hg := lt_trans one_pos m.gtG
  have hr := lt_trans one_pos m.gtR
  have hbm := sub_pos.mpr m.gtB
  have hvm := sub_pos.mpr m.gtV
  have hbs := sub_pos.mpr hlt
  have hsv : 0 < m.cS-m.cV := by
    unfold cS
    linarith only [m.ltVE, hg, hr]
  have hbg : 0 < m.cB-m.cG := by
    unfold cS at hlt
    linarith only [hlt, he, hr]
  have hsj : 0 < m.cS^2-m.cJ := by
    rw [show m.cS^2-m.cJ = m.cE^2+m.cG^2+m.cR^2+m.cJ by unfold cS cJ; ring]
    unfold cJ
    positivity
  rw [← sub_pos, show m.q3-m.cV*m.q2 =
      m.cA*((m.cB-m.cS)*(m.cS-m.cV)+(m.cS^2-m.cJ)) +
      m.cD*((m.cV-1)*((m.cB-1)*m.cG+m.cB+1)+2*(m.cB-m.cG)) +
      2*m.cK*(1+m.cV^2) by unfold q3 q2; ring]
  positivity

theorem obstruction (h : m.GTP) (h2 : 0 ≤ m.q2)
    (h3 : m.q0 * m.q3 ≤ m.q1 * m.q2) : False := by
  have hlt := m.cS_lt h2
  have h₁ := mul_le_mul_of_nonneg_right (m.q1_lt hlt).le h2
  have h₃ := mul_lt_mul_of_pos_left (m.q3_gt hlt) (m.q0_pos h)
  linarith only [h₁, h₃, h3]

set_option maxHeartbeats 1500000 in
theorem Q_factored (s : ℂ) :
    m.Q s =
      -m.cA*s*(1+m.cE*s)*(1+m.cG*s)*(1+m.cR*s)*(1-m.cB*s) +
      (1+s)^2*(1-s)*(m.cD*(1-m.cB*s)*(1+m.cG*s) +
        m.cK*(m.B-1-(m.B+1)*s)*(1+m.cV*s)) := by
  unfold Q q0 q1 q2 q3 q4 q5 cS cJ
  push_cast
  ring

private theorem linear_factor (x y : ℝ) (h : 0 < x-y) (s : ℂ) :
    ((x : ℂ)-y)*(1+(((x+y)/(x-y) : ℝ) : ℂ)*s) = x*(1+s)-y*(1-s) := by
  have hn : (x : ℂ)-y ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr h.ne'
  push_cast
  field_simp
  ring

private theorem beta_factor (s : ℂ) :
    (1-(m.b : ℂ))*(1-m.cB*s) = (1-s)-m.b*(1+s) := by
  have ht := linear_factor 1 m.b (sub_pos.mpr m.hB) (-s)
  unfold cB
  rw [Complex.ofReal_one, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    one_mul] at ht
  exact ht

private theorem unit_factor (x : ℝ) (hx : x < 1) (s : ℂ) :
    (1-(x : ℂ))*(1+(((1+x)/(1-x) : ℝ) : ℂ)*s) = (1+s)-x*(1-s) := by
  have ht := linear_factor 1 x (sub_pos.mpr hx) s
  rw [Complex.ofReal_one, one_mul] at ht
  exact ht

set_option maxHeartbeats 2000000 in
private theorem Q_cleared (s : ℂ) :
    m.Q s =
      -2*s*((1+s)-m.h*(1-s))*((1+s)-m.g*(1-s))*((1+s)-m.r*(1-s))*((1-s)-m.b*(1+s)) +
      (1+s)^2*(1-s)*(m.D*((1-s)-m.b*(1+s))*((1+s)-m.g*(1-s)) +
        m.k*(m.B-1-(m.B+1)*s)*(m.A*(1+s)-m.h*(1-s))) := by
  rw [Q_factored, ← unit_factor m.h m.hH, ← unit_factor m.g m.hG,
    ← unit_factor m.r m.hR, ← m.beta_factor, ← linear_factor m.A m.h m.gapAh]
  unfold cA cD cK cE cG cR cV
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one]
  ring

set_option maxHeartbeats 2000000 in
theorem Q_eq (s : ℂ) (hs : s ≠ 1) :
    m.Q s = (1-s)^5 * m.F ((1+s)/(1-s)) := by
  rw [Q_cleared]
  unfold F
  have hn : 1-s ≠ 0 := sub_ne_zero.mpr hs.symm
  field_simp
  ring

theorem Q_one : m.Q 1 ≠ 0 := by
  rw [show m.Q 1 = 32 * (m.b : ℂ) by rw [Q_cleared]; ring]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr m.hb.ne')

end
end BLP.Params
