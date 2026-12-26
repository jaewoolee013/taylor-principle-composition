import BLP.Classification

/-! The exceptional region is downward closed within the Taylor region.
The statement concerns determinacy in the strict spectral sense. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

theorem K_falls_after_zero (h : m.GTP) (hb : m.b < m.prodLag)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hk : m.K u ≤ 0) : m.K v < 0 := by
  have hi : u*m.K v - v*m.K u = -(v-u)*(m.q0 + 4*(m.prodLag-m.b)*u*v) := by
    unfold K; ring
  have hv := hu.trans huv
  have hp := m.q0_pos h
  have hb' := sub_pos.mpr hb
  have he := sub_pos.mpr huv
  have ht : 0 < (v-u)*(m.q0 + 4*(m.prodLag-m.b)*u*v) := by positivity
  exact neg_of_mul_neg_right (by linarith only [ht,hi,mul_nonpos_of_nonneg_of_nonpos hv.le hk] :
    u*m.K v < 0) hu.le

/-- A point in the closed negative quadrant detects failure exactly. The
proof uses the sign at −1, so no root can escape through the far endpoint. -/
theorem failure_iff (h : m.GTP) (hb : m.b < m.prodLag) :
    ¬m.Strict ↔ ∃ u : ℝ, 0 < u ∧ u < 2 ∧ m.J u ≤ 0 ∧ m.K u ≤ 0 := by
  rw [m.classify h]
  constructor
  · intro hn
    unfold Pass at hn
    push Not at hn
    obtain ⟨u,hu,ht,hj,hk⟩ := hn
    exact ⟨u,hu,ht,hj.le,hk⟩
  · rintro ⟨u,hu,ht,hj,hk⟩ hp
    rcases hj.eq_or_lt with he | he
    · exact (hp u hu ht he).not_ge hk
    have h₂ := m.K_falls_after_zero h hb hu ht hk
    have hend := m.minus_pos
    rw [circle_re, Real.cos_pi, show (1:ℝ)- -1 = 2 by norm_num] at hend
    have hj₂ : 0 < m.J 2 := by linarith only [hend,h₂]
    have hjc : Continuous m.J := by unfold J; fun_prop
    obtain ⟨v,⟨hv,hv'⟩,hz⟩ := intermediate_value_Ioo ht.le hjc.continuousOn
      (show 0 ∈ Set.Ioo (m.J u) (m.J 2) from ⟨he,hj₂⟩)
    exact (hp v (hu.trans hv) hv' hz).not_ge (m.K_falls_after_zero h hb hu hv hk).le

/-- Replace the two feedback coefficients, holding the private sector and
smoothing fixed. -/
def policyAt (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) : Params :=
  { m with p := p, y := y, hp := hp, hy := hy }

variable {p y : ℝ} {hp : 0 ≤ p} {hy : 0 ≤ y}

theorem GTP_mono (h : m.GTP) (h₁ : m.p ≤ p) (h₂ : m.y ≤ y) :
    (m.policyAt p y hp hy).GTP := by
  have ht : 0 ≤ (1-m.g)*(1-m.b)/(m.k*(m.v+1)) :=
    div_nonneg (mul_pos (sub_pos.mpr m.hG) (sub_pos.mpr m.hB)).le
      (mul_pos m.hk (add_pos m.hv one_pos)).le
  exact lt_of_lt_of_le h (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ht))

private theorem JK_mono (hb : m.b < m.prodLag)
    (h₁ : m.p ≤ p) (h₂ : m.y ≤ y) (u : ℝ) (hu : 0 ≤ u) :
    m.J u ≤ (m.policyAt p y hp hy).J u ∧ m.K u ≤ (m.policyAt p y hp hy).K u := by
  let d := (1-m.h)*(1-m.r)*(y-m.y)
  let a := (1-m.r)*(p-m.p)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (sub_pos.mpr m.hH).le (sub_pos.mpr m.hR).le)
    (sub_nonneg.mpr h₂)
  have ha : 0 ≤ a := mul_nonneg (sub_pos.mpr m.hR).le (sub_nonneg.mpr h₁)
  have hg := sub_pos.mpr (hb.trans m.prod_bounds.2.2.1)
  have he := sub_pos.mpr m.hG
  have hk := m.hk
  have hh := m.hh
  have hb₁ := m.hb
  have hb₂ := sub_pos.mpr m.hB
  have ham : 0 < m.A-m.h := by
    unfold A
    linarith [m.hH, mul_pos (sub_pos.mpr m.hH) m.hv]
  have hj : (m.policyAt p y hp hy).J u - m.J u = (m.g-m.b)*d + m.k*m.h*a := by
    simp only [J, C2, S, T, q0, cD, cK, D, B, prodLag, pairs, policyAt, A, a, d]
    ring
  have heq : (m.policyAt p y hp hy).K u - m.K u =
      ((1-m.b)*(1-m.g) + 2*m.b*u)*d + m.k*(m.A-m.h)*a := by
    simp only [K, S, q0, cD, cK, D, B, prodLag, pairs, policyAt, A, a, d]
    ring
  constructor
  · rw [← sub_nonneg,hj]; positivity
  · rw [← sub_nonneg,heq]; positivity

/-- Increasing either contemporaneous response, or both, preserves the
strict 3+2 root split. -/
theorem policy_mono_gtp (h : m.GTP) (hs : m.Strict) (h₁ : m.p ≤ p) (h₂ : m.y ≤ y) :
    (m.policyAt p y hp hy).Strict := by
  have ht := m.GTP_mono (hp:=hp) (hy:=hy) h h₁ h₂
  rcases le_or_gt m.prodLag m.b with hb | hb
  · exact (m.policyAt p y hp hy).product_strict ht hb
  by_contra hn
  obtain ⟨u,hu,hu',hj,hk⟩ := ((m.policyAt p y hp hy).failure_iff ht hb).mp hn
  obtain ⟨hj',hk'⟩ := m.JK_mono (hp:=hp) (hy:=hy) hb h₁ h₂ u hu.le
  exact (m.failure_iff h hb).mpr ⟨u,hu,hu',hj'.trans hj,hk'.trans hk⟩ hs

end
end BLP.Params
