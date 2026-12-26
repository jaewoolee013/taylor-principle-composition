import BLP.Discount
import Mathlib.Analysis.Real.Sqrt

/-! Explicit sharp lower bound on the discount factor for uniformity. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

def gapN : ℝ := 1-m.pairs+2*m.prodLag
def gapRad : ℝ := m.gapN*(1-m.prodLag)-m.prodLag*m.gapE
def cutoff : ℝ := 1 - (1-m.prodLag+m.gapN+2*Real.sqrt m.gapRad)/m.prodLag

theorem gapN_lower : (1-m.h)*(1-m.g) < m.gapN := by
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hh := m.hh
  have hg := m.hg
  rw [← sub_pos, show m.gapN-(1-m.h)*(1-m.g) =
    (1-m.r)*(m.h*(1-m.g)+m.g*(1-m.h)) by unfold gapN prodLag pairs; ring]
  positivity

theorem rad_strict : m.gapN^2 < m.gapRad := by
  have e₁ := mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hG)
  have e₂ := mul_pos (mul_pos m.hh m.hg) (sub_pos.mpr m.hR)
  have e₃ : m.h*m.g*(1-m.r) < m.pairs-3*m.prodLag := by
    unfold pairs prodLag
    linarith only [mul_pos (mul_pos m.hg m.hr) (sub_pos.mpr m.hH),
      mul_pos (mul_pos m.hh m.hr) (sub_pos.mpr m.hG)]
  have lt := mul_lt_mul_of_pos_left m.hR (mul_pos e₁ e₂)
  have he := mul_lt_mul_of_pos_left m.gapN_lower e₂
  have hf := mul_lt_mul_of_pos_right e₃ (e₁.trans m.gapN_lower)
  unfold gapRad gapN gapE
  unfold gapN at he hf
  unfold prodLag at he hf ⊢
  linarith only [lt,he,hf]

theorem lag_dominance (hb : m.prodLag ≤ m.b) : m.gapL ≤ 0 := by
  have p := m.prod_bounds
  have e₁ := mul_nonneg (sub_pos.mpr m.hH).le
    (sub_nonneg.mpr (show m.prodLag ≤ m.g*m.r by
      unfold prodLag; rw [mul_assoc]
      exact (mul_lt_of_lt_one_left (mul_pos m.hg m.hr) m.hH).le))
  have e₂ := mul_nonneg (sub_pos.mpr m.hG).le
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left p.2.2.2.le m.hh.le))
  have e₃ := mul_nonneg (sub_pos.mpr m.hR).le
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (p.2.2.2.trans m.hR).le (mul_pos m.hh m.hg).le))
  have e₄ := mul_le_mul_of_nonneg_right hb p.1.le
  unfold gapL pairs
  unfold prodLag at e₁ e₂ e₃ e₄ ⊢
  linarith only [e₁,e₂,e₃,e₄]

theorem cutoff_iff : m.cutoff ≤ m.b ↔ m.Safe := by
  have hp := m.prod_bounds.1
  have hn := (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hG)).trans m.gapN_lower
  have hs := m.rad_strict
  have he := Real.sq_sqrt ((sq_nonneg m.gapN).trans hs.le)
  have hr := Real.sqrt_nonneg m.gapRad
  have ht : m.gapN < Real.sqrt m.gapRad := by nlinarith only [hs,he,hr,hn]
  have h₁ : m.cutoff ≤ m.b ↔ m.gapL - 2*m.gapN ≤ 2*Real.sqrt m.gapRad := by
    unfold cutoff
    rw [sub_le_comm,le_div_iff₀ hp]
    have hl : m.gapL = (1-m.b)*m.prodLag - (1-m.prodLag-m.gapN) := by
      unfold gapL gapN; ring
    rw [hl]
    constructor <;> intro h <;> linarith
  have h₂ : (m.gapL-2*m.gapN)^2-4*m.gapRad =
      m.gapL^2-4*m.prodLag*m.gapZ := by
    unfold gapRad gapL gapN gapZ
    ring
  rw [h₁]
  constructor
  · intro h
    rcases le_or_gt m.gapL 0 with hl|hl
    · exact Or.inr (Or.inl hl)
    right; right
    have hx : 0 ≤ (2*Real.sqrt m.gapRad - (m.gapL-2*m.gapN)) *
        (2*Real.sqrt m.gapRad + (m.gapL-2*m.gapN)) :=
      mul_nonneg (sub_nonneg.mpr h) (by linarith only [ht,hl])
    linarith only [he,h₂,hx]
  · rintro (hb|hl|hd)
    · linarith only [hr,hn,m.lag_dominance hb]
    · linarith only [hr,hn,hl]
    by_contra! hx
    have hq := mul_self_lt_mul_self (by positivity : 0 ≤ 2*Real.sqrt m.gapRad) hx
    linarith only [he,h₂,hq,hd]

theorem cutoff_robustness :
    m.cutoff ≤ m.b ↔ ∀ n : Params, m.SamePersistence n → (n.Strict ↔ n.GTP) :=
  m.cutoff_iff.trans m.sharp_robustness

end
end BLP.Params
