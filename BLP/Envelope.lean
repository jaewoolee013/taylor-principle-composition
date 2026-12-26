import BLP.Frontier

/-! Sharp uniform criterion with the four persistence parameters fixed. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

def gapE : ℝ := (1-m.h)*(1-m.g)*(1-m.r)
def gapZ : ℝ := (1-m.b)*(1-m.pairs+2*m.prodLag)-m.gapE
def gapL : ℝ := (4-m.b)*m.prodLag-m.pairs
def gapPoly (u : ℝ) : ℝ := 4*m.prodLag*u^2-2*m.gapL*u+m.gapZ

def Safe : Prop := m.prodLag ≤ m.b ∨ m.gapL ≤ 0 ∨ m.gapL^2 ≤ 4*m.prodLag*m.gapZ

theorem gapE_pos : 0 < m.gapE :=
  mul_pos (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hG)) (sub_pos.mpr m.hR)

theorem gapZ_bound (hb : m.b < m.prodLag) :
    (m.h+m.g+m.r-m.b)*m.gapE < m.gapZ := by
  obtain ⟨_,ph,pg,pr⟩ := m.prod_bounds
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have h₁ := sub_pos.mpr (hb.trans ph)
  have h₂ := sub_pos.mpr (hb.trans pg)
  have h₃ := sub_pos.mpr (hb.trans pr)
  rw [← sub_pos, show m.gapZ-(m.h+m.g+m.r-m.b)*m.gapE =
    (m.h-m.b)*m.h*(1-m.g)*(1-m.r) +
    (m.g-m.b)*m.g*(1-m.h)*(1-m.r) +
    (m.r-m.b)*m.r*(1-m.h)*(1-m.g) by unfold gapZ gapE pairs prodLag; ring]
  positivity

theorem gapZ_pos (hb : m.b < m.prodLag) : 0 < m.gapZ :=
  (mul_pos (by linarith only [hb,m.prod_bounds.2.1,m.hg,m.hr] :
    0 < m.h+m.g+m.r-m.b) m.gapE_pos).trans (m.gapZ_bound hb)

theorem gap_identity (u : ℝ) :
    2*u*m.J u + m.K u = m.q0 + 2*u*(m.gapPoly u + m.g*m.D + m.k*m.h*m.B) := by
  unfold J K gapPoly gapL gapZ gapE C2 S T q0 cD cK prodLag pairs
  ring

theorem safe_iff (hs : m.Safe) : m.Strict ↔ m.GTP := by
  refine ⟨m.necessary, fun h => ?_⟩
  rcases le_or_gt m.prodLag m.b with hb|hb
  · exact m.product_strict h hb
  by_contra hn
  obtain ⟨u,hu,_,hj,hk⟩ := (m.failure_iff h hb).mp hn
  have hp := m.prod_bounds.1
  have hz := m.gapZ_pos hb
  have hpoly : 0 ≤ m.gapPoly u := by
    rcases hs with hs|hs|hs
    · exact (hb.not_ge hs).elim
    · unfold gapPoly
      linarith only [hz,mul_nonpos_of_nonpos_of_nonneg hs hu.le,
        mul_nonneg hp.le (sq_nonneg u)]
    · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*m.prodLag by positivity)
      rw [show 4*m.prodLag*m.gapPoly u =
          (4*m.prodLag*u-m.gapL)^2+4*m.prodLag*m.gapZ-m.gapL^2 by unfold gapPoly; ring]
      linarith only [hs,sq_nonneg (4*m.prodLag*u-m.gapL)]
  have he := sub_pos.mpr m.hH
  have ht := sub_pos.mpr m.hR
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have hk' := m.hk
  have hy := m.hy
  have hp' := m.hp
  have hx : 0 < 2*u*(m.gapPoly u + m.g*m.D + m.k*m.h*m.B) := by
    unfold D B
    positivity
  linarith only [hx,m.gap_identity u,hk,m.q0_pos h,mul_nonpos_of_nonneg_of_nonpos hu.le hj]

theorem vertex (h : ¬m.Safe) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ m.gapPoly u < 0 ∧
      0 < 2*(m.prodLag-m.b)*u - m.gapZ - (1-m.b)*m.gapE := by
  unfold Safe at h
  push Not at h
  obtain ⟨hb,hl,hd⟩ := h
  obtain ⟨hp,ph,pg,pr⟩ := m.prod_bounds
  have hhb : 1 < m.h+m.g+m.r := by
    have hx : 0 < (2*m.h-1)*(m.g*m.r) := by
      have hj := mul_pos (mul_pos m.hh m.hg) (sub_pos.mpr m.hR)
      have hk := mul_pos (mul_pos m.hh m.hr) (sub_pos.mpr m.hG)
      have hy := mul_pos m.hb hp
      unfold gapL pairs prodLag at hl
      unfold prodLag at hy
      linarith only [hl,hj,hk,hy]
    have hx' : 0 < (2*m.g-1)*(m.h*m.r) := by
      have hj := mul_pos (mul_pos m.hh m.hg) (sub_pos.mpr m.hR)
      have hk := mul_pos (mul_pos m.hg m.hr) (sub_pos.mpr m.hH)
      have hy := mul_pos m.hb hp
      unfold gapL pairs prodLag at hl
      unfold prodLag at hy
      linarith only [hl,hj,hk,hy]
    linarith only [pos_of_mul_pos_left hx (mul_pos m.hg m.hr).le,
      pos_of_mul_pos_left hx' (mul_pos m.hh m.hr).le,m.hr]
  have hz := (mul_lt_mul_of_pos_right (sub_lt_sub_right hhb m.b) m.gapE_pos).trans
    (m.gapZ_bound hb)
  have hM : m.gapL < m.prodLag-m.b := by
    have hg : m.T < m.S := by
      have e₁ := mul_pos (sub_pos.mpr m.hH)
        (sub_pos.mpr (show m.b < m.g*m.r by
          rw [prodLag,mul_assoc] at hb
          exact hb.trans (mul_lt_of_lt_one_left (mul_pos m.hg m.hr) m.hH)))
      have e₂ := mul_pos (sub_pos.mpr m.hG)
        (sub_pos.mpr (show m.b*m.h < m.h*m.r by
          rw [mul_comm m.b]; exact mul_lt_mul_of_pos_left (hb.trans pr) m.hh))
      have e₃ := mul_pos (sub_pos.mpr m.hR)
        (sub_pos.mpr (mul_lt_mul_of_pos_right m.hB (mul_pos m.hh m.hg)))
      unfold S T prodLag pairs
      linarith only [e₁,e₂,e₃]
    unfold T S at hg
    unfold gapL
    unfold pairs prodLag at hg ⊢
    linarith only [hg]
  let u := m.gapL / (4*m.prodLag)
  have hw : 0 < 4*m.prodLag := by positivity
  have hu : 0 < u := div_pos hl hw
  have hu' : u < 1 := (div_lt_one hw).mpr (by linarith only [hp,hM,m.hb])
  have hv : 4*m.prodLag*u = m.gapL := mul_div_cancel₀ _ hw.ne'
  have hn : m.gapZ < m.gapL*u := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [show 4*m.prodLag*(m.gapL*u) = m.gapL*(4*m.prodLag*u) by ring, hv, ← sq]
    exact hd
  refine ⟨u,hu,hu',?_,?_⟩
  · unfold gapPoly
    linarith only [hn,congrArg (fun x => x*u) hv]
  · linarith only [hz,hn,mul_lt_mul_of_pos_right hM hu]

end
end BLP.Params
