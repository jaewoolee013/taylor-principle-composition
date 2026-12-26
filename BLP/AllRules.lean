import BLP.Weights
/-! An exact test for the whole family of Taylor rules in one economy. -/
namespace BLP.Params
noncomputable section
variable (m : Params)
set_option maxHeartbeats 2200000

def baseRule := m.policyAt 1 0 one_pos.le le_rfl
def pivot := (m.baseCost + m.k*m.A)/(2*m.excess)

def allRules : Prop :=
  ∀ (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y),
    (m.policyAt p y hp hy).GTP → (m.policyAt p y hp hy).Strict

theorem pivot_pos (hb : m.b < m.prodLag) : 0 < m.pivot := by
  have hp : 0 < m.baseCost := lt_trans
    (mul_pos (mul_pos (sub_pos.mpr m.hB) (sub_pos.mpr m.hG)) (sub_pos.mpr m.hR))
    (m.cost_lower hb)
  exact div_pos (add_pos hp (mul_pos m.hk (m.hh.trans m.mix_A)))
    (mul_pos (by norm_num) (sub_pos.mpr hb))

theorem pivot_K (hb : m.b < m.prodLag) (u : ℝ) :
    m.baseRule.K u = 4*m.excess*u*(m.pivot-u) := by
  have he : 0 < m.excess := sub_pos.mpr hb
  have h : 2*m.excess*m.pivot = m.baseCost+m.k*m.A :=
    mul_div_cancel₀ _ (mul_pos (by norm_num) he).ne'
  have hf : m.baseRule.q0 = 0 := by simp [baseRule,policyAt,q0,cD,cK,A,B,D]
  have hd : m.baseRule.D = 0 := by simp [baseRule,policyAt,D]
  rw [mix_K,hf,hd]
  change 0+2*u*(m.baseCost+m.b*0+m.k*m.A-2*m.excess*u) = _
  linarith only [congrArg (fun z => z*u) h]

theorem pivot_J (u : ℝ) : m.baseRule.J u =
    4*m.prodLag*u^2+2*m.tilt*u-(1-m.b)*m.gapE-m.k*(m.A-m.h) := by
  rw [mix_J]
  simp only [baseRule,policyAt,B,D,prodLag,tilt,pairs,gapE,A]
  ring

theorem pure_difference (p : ℝ) (hp : 0 ≤ p) (u : ℝ) :
    (m.policyAt p 0 hp le_rfl).J u =
        m.baseRule.J u + m.k*m.h*(1-m.r)*(p-1) ∧
    (m.policyAt p 0 hp le_rfl).K u =
        m.baseRule.K u + m.k*(m.A-m.h)*(1-m.r)*(p-1) := by
  constructor
  · rw [mix_J,mix_J]
    simp only [baseRule,policyAt,B,D,prodLag,tilt,pairs,gapE,A]
    ring
  · rw [mix_K,mix_K]
    simp only [baseRule,policyAt,baseCost,excess,prodLag,pairs,gapE,q0,cD,cK,A,B,D]
    ring

theorem pivot_suffices (hb : m.b < m.prodLag) (hc : 0 ≤ m.baseRule.J m.pivot) :
    m.allRules := by
  intro p y hp hy gt
  let n := m.policyAt p y hp hy
  have hg : 1 < n.response := gt
  have hpos := (one_pos.trans hg).le
  let l := m.policyAt n.response 0 hpos le_rfl
  have ge : l.response = n.response := by simp [l,policyAt,response]
  have gl : l.GTP := show 1 < l.response from hg.trans_eq ge.symm
  have hstrict : l.Strict := by
    by_contra hn
    obtain ⟨u,hu,_,hj,hk⟩ := (l.failure_iff gl hb).mp hn
    obtain ⟨ej,ek⟩ := m.pure_difference n.response hpos u
    have a := mul_pos (mul_pos (mul_pos m.hk m.hh) (sub_pos.mpr m.hR)) (sub_pos.mpr hg)
    have c := mul_pos (mul_pos (mul_pos m.hk (sub_pos.mpr m.mix_A))
      (sub_pos.mpr m.hR)) (sub_pos.mpr hg)
    have hK : m.baseRule.K u < 0 := by
      change (m.policyAt n.response 0 hpos le_rfl).K u ≤ 0 at hk
      rw [ek] at hk
      exact lt_of_lt_of_le (lt_add_of_pos_right _ c) hk
    rw [m.pivot_K hb u] at hK
    have ht := sub_neg.mp (neg_of_mul_neg_right hK
      (mul_pos (mul_pos (by norm_num) (show 0 < m.excess from sub_pos.mpr hb)) hu).le)
    have hs := hc.trans_lt (m.baseRule.increasing_J hb (m.pivot_pos hb).le ht)
    change (m.policyAt n.response 0 hpos le_rfl).J u ≤ 0 at hj
    rw [ej] at hj
    exact (add_pos hs a).not_ge hj
  exact l.composition hp hy hstrict ge.le hy

theorem pivot_counterexample (hb : m.b < m.prodLag) (hc : m.baseRule.J m.pivot < 0) :
    ∃ (p : ℝ) (hp : 0 ≤ p), 1 < p ∧
      let n := m.policyAt p 0 hp le_rfl
      n.GTP ∧ n.inside = 1 ∧ n.onCircle = 0 ∧ n.outside = 4 := by
  have hv := m.pivot_pos hb
  have hv' : m.pivot < 1 := by
    by_contra! ht
    have he := m.baseRule.left_arc (m.pivot-1) (sub_nonneg.mpr ht)
    rw [show 1+(m.pivot-1)=m.pivot by ring, m.pivot_K hb] at he
    linarith only [he,mul_neg_of_pos_of_neg hv hc]
  have hx : 0 < m.excess := sub_pos.mpr hb
  have hn : m.baseRule.K 2 < 0 := by
    rw [m.pivot_K hb]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [hv'])
  have htwo := m.baseRule.left_arc 1 one_pos.le
  rw [show (1:ℝ)+1 = 2 by norm_num] at htwo
  have hjc : Continuous m.baseRule.J := by unfold J; fun_prop
  obtain ⟨u,⟨hu,ht⟩,hj⟩ := intermediate_value_Ioo
    (show m.pivot ≤ 2 by linarith only [hv']) hjc.continuousOn
    (show m.baseRule.J m.pivot / 2 ∈ Set.Ioo (m.baseRule.J m.pivot) (m.baseRule.J 2)
      from ⟨by linarith only [hc], by linarith only [hc,hn,htwo]⟩)
  have hu' := hv.trans hu
  have hj' : m.baseRule.J u < 0 := by rw [hj]; linarith only [hc]
  have hk' : m.baseRule.K u < 0 := by
    rw [m.pivot_K hb]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu)
  let a := m.k*m.h*(1-m.r)
  let c := m.k*(m.A-m.h)*(1-m.r)
  have ha : 0 < a := mul_pos (mul_pos m.hk m.hh) (sub_pos.mpr m.hR)
  have hcc : 0 < c := mul_pos (mul_pos m.hk (sub_pos.mpr m.mix_A)) (sub_pos.mpr m.hR)
  let l := -m.baseRule.J u/a
  let w := -m.baseRule.K u/c
  have h₀ : 0 < min l w := lt_min (div_pos (neg_pos.mpr hj') ha) (div_pos (neg_pos.mpr hk') hcc)
  let p := 1+min l w/2
  have hp : 1 < p := by unfold p; linarith only [h₀]
  have hp' := (one_pos.trans hp).le
  have ht' : p-1 < min l w := by unfold p; linarith only [h₀]
  have gt : (m.policyAt p 0 hp' le_rfl).GTP := by simpa [policyAt,GTP] using hp
  refine ⟨p,hp',hp,gt,?_⟩
  obtain ⟨hj₁,hk₁⟩ := m.pure_difference p hp' u
  apply (m.policyAt p 0 hp' le_rfl).explosive_below gt hb hu' ht
  · rw [hj₁]
    have ht₁ : (p-1)*a < -m.baseRule.J u := (lt_div_iff₀ ha).mp
      (ht'.trans_le (min_le_left l w))
    unfold a at ht₁
    linarith only [ht₁]
  · rw [hk₁]
    have ht₁ : (p-1)*c < -m.baseRule.K u := (lt_div_iff₀ hcc).mp
      (ht'.trans_le (min_le_right l w))
    unfold c at ht₁
    linarith only [ht₁]

theorem all_rules_iff : m.allRules ↔ m.prodLag ≤ m.b ∨ 0 ≤ m.baseRule.J m.pivot := by
  rcases le_or_gt m.prodLag m.b with hb|hb
  · exact iff_of_true (fun p y hp hy gt => (m.policyAt p y hp hy).product_strict gt hb) (.inl hb)
  refine ⟨fun hall => .inr ?_,fun hc => m.pivot_suffices hb (hc.resolve_left hb.not_ge)⟩
  by_contra! hn
  obtain ⟨p,hp,_,gt,hi,_⟩ := m.pivot_counterexample hb hn
  have hs := (m.policyAt p 0 hp le_rfl).strict_iff.mp (hall p 0 hp le_rfl gt)
  linarith only [hi,hs.1]
end
end BLP.Params
