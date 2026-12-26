import BLP.Envelope

/-! Policy composition, keeping the private economy and smoothing unchanged. -/
namespace BLP.Params
noncomputable section
set_option maxHeartbeats 2000000
variable (m : Params)

def response : ℝ := m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y
def excess : ℝ := m.prodLag-m.b
def tilt : ℝ := m.pairs-3*m.prodLag-m.b*(1-m.prodLag)
def baseCost : ℝ := (1-m.b)*(1-m.pairs+2*m.prodLag)-m.b*m.gapE
def loading : ℝ := (1-m.b)*(1-m.g)/(m.g-m.b)

theorem mix_J (u : ℝ) : m.J u = 4*m.prodLag*u^2+2*m.tilt*u -
    (1-m.b)*m.gapE + (m.g-m.b)*m.D + m.k*(m.h*(m.B-1)-(m.A-m.h)) := by
  unfold J C2 q0 cD cK S T tilt pairs prodLag gapE
  ring

theorem mix_K (u : ℝ) : m.K u = m.q0 +
    2*u*(m.baseCost + m.b*m.D + m.k*m.A - 2*m.excess*u) := by
  unfold K S baseCost gapE excess
  ring

theorem mix_tilt (hb : m.b < m.prodLag) :
    ((1-m.h)+(1-m.r)+m.loading)*m.excess < m.tilt := by
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have h₀ := m.hb
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hd := sub_pos.mpr m.hB
  have hgb := sub_pos.mpr (hb.trans m.prod_bounds.2.2.1)
  have hc : m.loading*m.excess < m.h*(m.r-m.b)*(1-m.g) := by
    rw [loading,div_mul_eq_mul_div,div_lt_iff₀ hgb,← sub_pos]
    rw [show m.h*(m.r-m.b)*(1-m.g)*(m.g-m.b) -
          (1-m.b)*(1-m.g)*m.excess =
        (1-m.g)*m.b*((1-m.h)*(1-m.b)+m.h*(1-m.g)*(1-m.r)) by
        unfold excess prodLag; ring]
    positivity
  have ha : 0 < (1-m.h)^2*m.g*m.r := by positivity
  have h₁ : 0 < m.h*m.g*(1-m.r)^2 := by positivity
  have h₂ := mul_pos (mul_pos ht h₀) (sub_pos.mpr ((mul_lt_of_lt_one_right hh m.hG).trans m.hH))
  unfold excess prodLag at hc
  unfold tilt excess prodLag pairs
  linarith only [hc,ha,h₁,h₂]

theorem cost_lower (hb : m.b < m.prodLag) :
    (1-m.b)*(1-m.g)*(1-m.r) < m.baseCost := by
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hd := sub_pos.mpr m.hB
  have hg := m.hg
  have h₁ := sub_pos.mpr (hb.trans m.prod_bounds.2.2.2)
  rw [← sub_pos,show m.baseCost - (1-m.b)*(1-m.g)*(1-m.r) =
    (1-m.h)*((1-m.b)*m.g*(1-m.r) +
    (1-m.g)*(m.r-m.b)) by
    unfold baseCost gapE pairs prodLag; ring]
  positivity

theorem mix_loading (hb : m.b < m.prodLag) :
    0 < m.loading := div_pos (mul_pos (sub_pos.mpr m.hB) (sub_pos.mpr m.hG))
      (sub_pos.mpr (hb.trans m.prod_bounds.2.2.1))

theorem mix_D : 0 ≤ m.D :=
  mul_nonneg (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hR)).le m.hy

theorem mix_A : m.h < m.A := by
  unfold A
  linarith only [m.hH,mul_pos (sub_pos.mpr m.hH) m.hv]

/-- Whenever a failure is possible, shifting to output at fixed long-run
response strictly raises J. -/
theorem tilt_on_failure (hb : m.b < m.prodLag) (h : m.GTP) (hn : ¬ m.Strict) :
    m.h*m.loading < m.A-m.h := by
  obtain ⟨u,hu,_,hj,hk⟩ := (m.failure_iff h hb).mp hn
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hd := sub_pos.mpr m.hB
  have hl := m.mix_loading hb
  have ha := m.mix_A
  have hv := m.hk
  have hgb := sub_pos.mpr (hb.trans m.prod_bounds.2.2.1)
  have hc := m.cost_lower hb
  have hs : 0 < m.baseCost := lt_trans (by positivity) hc
  have ha' := lt_trans m.hh ha
  have hu' : m.baseCost+m.k*m.A < 2*m.excess*u := by
    have ha₁ : m.baseCost+m.b*m.D+m.k*m.A-2*m.excess*u < 0 := by
      apply neg_of_mul_neg_right _ (show 0 ≤ 2*u by positivity)
      linarith only [m.mix_K u,m.q0_pos h,hk]
    linarith only [ha₁,mul_nonneg m.hb.le m.mix_D]
  have ht₁ : (1-m.b)*m.gapE + m.k*m.A*((1-m.r)+m.loading) < 2*m.tilt*u := by
    have hq := mul_lt_mul_of_pos_right (m.mix_tilt hb) hu
    have hs₁ := mul_lt_mul_of_pos_left hu'
      (show 0 < (1-m.h)+(1-m.r)+m.loading by positivity)
    have ht₂ := mul_lt_mul_of_pos_left hc he
    unfold gapE
    linarith only [hq,hs₁,ht₂,mul_pos he (mul_pos hv ha'),mul_pos ht hs,mul_pos hl hs]
  have hB : m.r ≤ m.B := le_add_of_nonneg_right (mul_nonneg ht.le m.hp)
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [ht₁,hj,m.mix_J u,mul_nonneg hgb.le m.mix_D,
    mul_nonneg m.prod_bounds.1.le (sq_nonneg u),
    mul_le_mul_of_nonneg_left hB (mul_pos hv m.hh).le,
    mul_pos (mul_pos hv (sub_pos.mpr ha)) (add_pos ht hl)]

end
end BLP.Params
