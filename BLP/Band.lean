import BLP.AllRules
/-! A sharp interval of Phillips coefficients when the lag parameters,
discount and inverse labor elasticity are held fixed. -/
namespace BLP.Params
noncomputable section
variable (m : Params)
set_option maxHeartbeats 1800000

def aBand := m.prodLag*m.A^2
def bBand := 2*m.prodLag*m.baseCost*m.A + m.tilt*m.excess*m.A - m.excess^2*(m.A-m.h)
def cBand := m.prodLag*m.baseCost^2 + m.tilt*m.excess*m.baseCost -
    m.excess^2*(1-m.b)*m.gapE
def polyBand (x : ℝ) := m.aBand*x^2 + m.bBand*x + m.cBand
def discriminant := m.bBand^2 - 4*m.aBand*m.cBand
def loBand := (-m.bBand - Real.sqrt m.discriminant)/(2*m.aBand)
def hiBand := (-m.bBand + Real.sqrt m.discriminant)/(2*m.aBand)

theorem aBand_pos : 0 < m.aBand :=
  mul_pos m.prod_bounds.1 (pow_pos (m.hh.trans m.mix_A) _)

theorem cBand_pos (hb : m.b < m.prodLag) : 0 < m.cBand := by
  have hh := sub_pos.mpr m.hH
  have hr := sub_pos.mpr m.hR
  have hx : 0 < m.excess := sub_pos.mpr hb
  have hl := m.mix_loading hb
  have h₁ : (1-m.h)*m.excess < m.tilt :=
    lt_trans (mul_lt_mul_of_pos_right
      (show 1-m.h < (1-m.h)+(1-m.r)+m.loading by linarith only [hr,hl]) hx)
      (m.mix_tilt hb)
  have hc := m.cost_lower hb
  have hv : 0 < m.baseCost := lt_trans
    (mul_pos (mul_pos (sub_pos.mpr m.hB) (sub_pos.mpr m.hG)) hr) hc
  have ht := mul_lt_mul_of_pos_right h₁ (mul_pos hx hv)
  have hu := mul_lt_mul_of_pos_right hc (mul_pos hh (pow_pos hx 2))
  unfold cBand gapE
  linarith only [ht,hu,mul_pos m.prod_bounds.1 (pow_pos hv 2)]

theorem band_identity (hb : m.b < m.prodLag) :
    m.polyBand m.k = m.excess^2*m.baseRule.J m.pivot := by
  have hx : 0 < m.excess := sub_pos.mpr hb
  rw [m.pivot_J]
  unfold polyBand aBand bBand cBand pivot
  field_simp
  ring

theorem policy_band (hb : m.b < m.prodLag) : m.allRules ↔ 0 ≤ m.polyBand m.k := by
  rw [all_rules_iff,or_iff_right hb.not_ge,m.band_identity hb]
  exact (mul_nonneg_iff_of_pos_left (pow_pos (show 0 < m.excess from sub_pos.mpr hb) 2)).symm

theorem band_square (x : ℝ) : 4*m.aBand*m.polyBand x =
    (2*m.aBand*x+m.bBand)^2-m.discriminant := by
  unfold polyBand discriminant
  ring

theorem rootsBand (hb : m.b < m.prodLag) (hn : m.bBand < 0)
    (hp : 0 < m.discriminant) : 0 < m.loBand ∧ m.loBand < m.hiBand := by
  have hs := Real.sqrt_pos_of_pos hp
  have he := Real.sq_sqrt hp.le
  have h₀ := mul_pos (mul_pos (show (0:ℝ)<4 by norm_num) m.aBand_pos) (m.cBand_pos hb)
  have hk : Real.sqrt m.discriminant < -m.bBand := by
    by_contra! h
    have hh := pow_le_pow_left₀ (neg_pos.mpr hn).le h 2
    unfold discriminant at *
    linarith only [he,hh,h₀]
  have hd := mul_pos (show (0:ℝ)<2 by norm_num) m.aBand_pos
  exact ⟨div_pos (sub_pos.mpr hk) hd,
    (div_lt_div_iff_of_pos_right hd).mpr (by linarith only [hs])⟩

theorem slope_interval (hb : m.b < m.prodLag) :
    ¬ m.allRules ↔ m.bBand < 0 ∧ 0 < m.discriminant ∧
       m.loBand < m.k ∧ m.k < m.hiBand := by
  rw [m.policy_band hb,not_le]
  have ha := m.aBand_pos
  have hc := m.cBand_pos hb
  have hk := m.hk
  have hd := mul_pos (show (0:ℝ)<2 by norm_num) ha
  rw [loBand,hiBand,div_lt_iff₀ hd,lt_div_iff₀ hd]
  constructor
  · intro hf
    have hl : m.bBand < 0 := by
      by_contra! hn
      unfold polyBand at hf
      exact hf.not_ge (add_nonneg (add_nonneg
        (mul_nonneg ha.le (sq_nonneg m.k)) (mul_nonneg hn hk.le)) hc.le)
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*m.aBand by positivity) hf
    rw [m.band_square] at hn
    have hp : 0 < m.discriminant := lt_of_le_of_lt (sq_nonneg _) (sub_neg.mp hn)
    have he := Real.sq_sqrt hp.le
    refine ⟨hl,hp,?_,?_⟩
    · by_contra! h
      have hz : Real.sqrt m.discriminant ≤ -(2*m.aBand*m.k+m.bBand) := by
        linarith only [h]
      linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2,he,hn]
    · by_contra! h
      have hz : Real.sqrt m.discriminant ≤ 2*m.aBand*m.k+m.bBand := by
        linarith only [h]
      linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2,he,hn]
  · rintro ⟨_,hp,hl,hu⟩
    have he := Real.sq_sqrt hp.le
    have h₁ : 0 < Real.sqrt m.discriminant+(2*m.aBand*m.k+m.bBand) := by
      linarith only [hl]
    have h₂ : 0 < Real.sqrt m.discriminant-(2*m.aBand*m.k+m.bBand) := by
      linarith only [hu]
    apply neg_of_mul_neg_right _ (show 0 ≤ 4*m.aBand by positivity)
    linarith only [m.band_square m.k,mul_pos h₁ h₂,he]

end
end BLP.Params
