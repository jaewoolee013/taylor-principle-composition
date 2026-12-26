import BLP.Envelope
/-! A sufficient condition that allows arbitrary persistence.
The Calvo corollary holds even when all three lag coefficients exceed b. -/
namespace BLP.Params
noncomputable section
set_option maxHeartbeats 800000
variable (m : Params)

theorem slope_iff (hs : m.g*(1-m.b)^2 ≤ 4*m.k) : m.Strict ↔ m.GTP := by
  refine ⟨m.necessary, fun h => ?_⟩
  rcases le_or_gt m.prodLag m.b with hb | hb
  · exact m.product_strict h hb
  by_contra hn
  obtain ⟨u,hu,_,hj,hk⟩ := (m.failure_iff h hb).mp hn
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hl : m.gapL ≤ m.prodLag*(1-m.b) := by
    unfold gapL pairs prodLag
    linarith only [mul_pos (mul_pos hg hr) he, mul_pos (mul_pos hh hr) hf,
      mul_pos (mul_pos hh hg) ht]
  have hbound : 0 ≤ m.gapPoly u + m.k*m.h*m.r := by
    have hs' : m.prodLag*(1-m.b)^2 ≤ 4*m.k*m.h*m.r := by
      unfold prodLag
      linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hh hr).le]
    unfold gapPoly
    linarith only [mul_le_mul_of_nonneg_right hl hu.le, m.gapZ_pos hb, hs',
      mul_nonneg m.prod_bounds.1.le (sq_nonneg (4*u-(1-m.b)))]
  have hy := m.hy
  have hp := m.hp
  have ha := m.hk
  have hpos : 0 ≤ m.gapPoly u + m.g*m.D + m.k*m.h*m.B := by
    unfold D B
    linarith only [hbound, mul_nonneg hg.le (mul_nonneg (mul_pos he ht).le hy),
      mul_nonneg (mul_pos ha hh).le (mul_nonneg ht.le hp)]
  linarith only [m.gap_identity u, hk, m.q0_pos h,
    mul_nonpos_of_nonneg_of_nonpos hu.le hj, mul_nonneg hu.le hpos]

theorem calvo_slope {α : ℝ} (ha : 0 < α) (hb : 99/100 ≤ m.b)
    (hc : α ≤ 97/100) (hv : m.v ≤ 6)
    (he : m.k = (1-α*m.b)*(1-α)/(α*(1+8*m.v))) :
    (1-m.b)^2 ≤ 4*m.k := by
  have hd := sub_pos.mpr m.hB
  have ht : 3/100 ≤ 1-α := by linarith only [hc]
  have hw : 0 < 1+8*m.v := by linarith only [m.hv]
  have hp : α*(1-m.b) ≤ (97/100)*(1/100) :=
    mul_le_mul hc (by linarith only [hb]) hd.le (by norm_num)
  have hh : α*(1-m.b)*(1-m.b) ≤ α*(1-m.b)*(1/100) :=
    mul_le_mul_of_nonneg_left (by linarith only [hb]) (mul_pos ha hd).le
  rw [he, ← mul_div_assoc, le_div_iff₀ (mul_pos ha hw)]
  linarith only [hp,hh, mul_le_mul_of_nonneg_right hv (mul_nonneg ha.le (sq_nonneg (1-m.b))),
    mul_le_mul_of_nonneg_right ht (mul_pos ha hd).le,
    mul_le_mul ht ht (by norm_num) (by linarith only [ht])]

theorem calvo_iff {α : ℝ} (ha : 0 < α) (hb : 99/100 ≤ m.b)
    (hc : α ≤ 97/100) (hv : m.v ≤ 6)
    (he : m.k = (1-α*m.b)*(1-α)/(α*(1+8*m.v))) : m.Strict ↔ m.GTP :=
  m.slope_iff ((mul_le_of_le_one_left (sq_nonneg (1-m.b)) m.hG.le).trans
    (m.calvo_slope ha hb hc hv he))

end
end BLP.Params
