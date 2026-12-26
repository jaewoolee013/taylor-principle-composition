import BLP.CircleDefs

/-! In the entire region β ≥ ηγρ the Rouché condition follows from
the Taylor inequality. Outside it J is strictly increasing on [0,2]. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

private theorem nn_D : 0 ≤ m.D :=
  mul_nonneg (mul_nonneg (sub_pos.mpr m.hH).le (sub_pos.mpr m.hR).le) m.hy

private theorem one_le_A : 1 ≤ m.A :=
  le_add_of_nonneg_right (mul_pos (sub_pos.mpr m.hH) m.hv).le

theorem prod_bounds : 0 < m.prodLag ∧ m.prodLag < m.h ∧
    m.prodLag < m.g ∧ m.prodLag < m.r := by
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have h₁ := mul_lt_of_lt_one_right hh m.hG
  have h₂ := mul_lt_of_lt_one_left hg m.hH
  have h₃ := mul_lt_of_lt_one_right (mul_pos hh hg) m.hR
  exact ⟨mul_pos (mul_pos hh hg) hr, h₃.trans h₁, h₃.trans h₂,
    mul_lt_of_lt_one_left hr (h₁.trans m.hH)⟩

/-- A crossing with nonpositive real part would force S > 0. This
restricts the discount factor and the initial value of the quadratic. -/
private theorem if_pos_S (hs : 0 < m.S) :
    1-m.b < m.b*(1-m.g) ∧ m.prodLag < m.h*m.b := by
  have hh := m.hh
  have hr := m.hr
  have eh := sub_pos.mpr m.hH
  have eg := sub_pos.mpr m.hG
  have er := sub_pos.mpr m.hR
  have eb := sub_pos.mpr m.hB
  have he : (1-m.h)*(1-m.r) ≤ 1-m.pairs+2*m.prodLag := by
    rw [show 1-m.pairs+2*m.prodLag = (1-m.h)*(1-m.r) +
        (1-m.g)*(m.h*(1-m.r)+m.r*(1-m.h)) by unfold pairs prodLag; ring]
    exact le_add_of_nonneg_right (by positivity)
  have hbe : 1-m.b < m.b*(1-m.g) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos eh er).le
    unfold S at hs
    linarith only [hs,mul_le_mul_of_nonneg_left he eb.le, mul_nonneg m.hb.le m.nn_D,
      mul_pos m.hk (one_pos.trans_le m.one_le_A)]
  have hbg : m.g < m.b := by linarith only [hbe,mul_pos eb eg]
  have gr := (mul_lt_of_lt_one_right m.hg m.hR).trans hbg
  refine ⟨hbe,?_⟩
  unfold prodLag
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left gr hh

private theorem bound_C2 (h : m.GTP) (hs : 0 < m.S) :
    (1-m.h)*m.C2 ≤ m.q0 := by
  have eh := sub_pos.mpr m.hH
  have er := sub_pos.mpr m.hR
  have eg := sub_pos.mpr m.hG
  have eb := sub_pos.mpr m.hB
  have hh := m.hh
  have hk := m.hk
  have ham := sub_pos.mpr (m.hH.trans_le m.one_le_A)
  have hd := m.nn_D
  have ha := sub_nonneg.mpr m.one_le_A
  have hhg := sub_pos.mpr (m.if_pos_S hs).1
  by_cases ht : m.B ≤ 1
  · have ha' := one_pos.trans_le m.one_le_A
    have hc : m.C2 ≤ 0 := by
      unfold C2
      linarith only [mul_nonneg hd hhg.le,
        mul_pos (mul_pos (mul_pos eb eh) eg) er, mul_pos hk ham,
        mul_nonneg (mul_pos hk ha').le (sub_nonneg.mpr ht)]
    exact (mul_nonpos_of_nonneg_of_nonpos eh.le hc).trans (m.q0_pos h).le
  · have hB := sub_pos.mpr (lt_of_not_ge ht)
    have h₁ := mul_nonneg (mul_nonneg (mul_pos hk hh).le ha) hB.le
    have h₂ := mul_nonneg (mul_nonneg eh.le hd) hhg.le
    have h₃ := mul_pos eh (mul_pos (mul_pos (mul_pos eb eh) eg) er)
    have h₄ := mul_pos eh (mul_pos hk ham)
    have h₅ := mul_nonneg hd (mul_pos eb eg).le
    unfold q0 cK cD C2
    linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem bound_S (hs : 0 < m.S) : m.S < (1-m.h)*m.T := by
  have eh := sub_pos.mpr m.hH
  have er := sub_pos.mpr m.hR
  have eg := sub_pos.mpr m.hG
  have eb := sub_pos.mpr m.hB
  have hh := m.hh
  have hk := m.hk
  have hd := m.nn_D
  have ha := one_pos.trans_le m.one_le_A
  have bb := m.hb
  have hbg : m.g < m.b := by linarith only [(m.if_pos_S hs).1, mul_pos eb eg]
  have he := sub_pos.mpr ((mul_lt_of_lt_one_right m.hg m.hR).trans hbg)
  rw [← sub_pos, show (1-m.h)*m.T - m.S =
      (1-m.h)^2*(m.b-m.g*m.r)+(1-m.b)*m.h*(1-m.g)*(1-m.r) +
      m.h*(m.b*m.D+m.k*m.A) by unfold T S prodLag pairs; ring]
  positivity

theorem product_test (h : m.GTP) (hb : m.prodLag ≤ m.b) : m.Pass := by
  intro u hu _ hj
  by_contra! hn
  have hs : 0 < m.S := by
    by_contra! hs
    unfold K at hn
    linarith only [hn,m.q0_pos h, mul_nonpos_of_nonpos_of_nonneg hs hu.le,
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg u)]
  have h₁ := m.bound_C2 h hs
  have h₂ := mul_lt_mul_of_pos_right (m.bound_S hs) hu
  have h₃ := mul_nonneg (sub_pos.mpr (m.if_pos_S hs).2).le (sq_nonneg u)
  have h₄ := mul_nonpos_of_nonneg_of_nonpos m.hh.le hn
  have h₅ : m.h * m.K u - m.J u =
      m.q0-(1-m.h)*m.C2 + 2*((1-m.h)*m.T-m.S)*u +
      4*(m.h*m.b-m.prodLag)*u^2 - m.h*m.J u := by unfold J K; ring
  rw [hj] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem positive_slope (hb : m.b < m.prodLag) : m.T < m.S := by
  obtain ⟨hp,ph,pg,pr⟩ := m.prod_bounds
  have h₁ := mul_nonneg (sub_pos.mpr m.hH).le
    (sub_nonneg.mpr (show m.prodLag ≤ m.g*m.r by
      unfold prodLag; rw [mul_assoc]; exact (mul_lt_of_lt_one_left (mul_pos m.hg m.hr) m.hH).le))
  have h₂ := mul_nonneg (sub_pos.mpr m.hG).le
    (sub_nonneg.mpr (show m.prodLag*m.h ≤ m.h*m.r by
      rw [mul_comm m.prodLag]; exact mul_le_mul_of_nonneg_left pr.le m.hh.le))
  have h₃ := mul_nonneg (sub_pos.mpr m.hR).le
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pr.trans m.hR).le (mul_pos m.hh m.hg).le))
  have h₄ := mul_pos (sub_pos.mpr hb) (sub_pos.mpr (pr.trans m.hR))
  unfold T S pairs
  unfold prodLag at *
  linarith only [h₁,h₂,h₃,h₄]

theorem increasing_J (hb : m.b < m.prodLag) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) : m.J u < m.J v := by
  have h₁ := mul_lt_mul_of_pos_left huv (sub_pos.mpr (m.positive_slope hb))
  have h₂ := mul_nonneg m.prod_bounds.1.le (sub_nonneg.mpr (pow_le_pow_left₀ hu huv.le 2))
  unfold J
  linarith only [h₁, h₂]

end
end BLP.Params
