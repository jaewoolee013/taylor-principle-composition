import BLP.Frontier
/-! Failure with fixed policy, fixed labour and substitution elasticities
and the firm-specific Calvo slope as in the 2014 online appendix. -/
namespace BLP.Params
noncomputable section
set_option maxHeartbeats 2500000

theorem pow_bound (d : ℝ) (hd : 0 < d) (hb : d ≤ 1/100) (n : ℕ) :
    d^n ≤ (1/100:ℝ)^n := pow_le_pow_left₀ hd.le hb n

def stick (d : ℝ) : ℝ := 1-d^2/10

theorem sticky (d : ℝ) (hd : 0 < d) (hb : d ≤ 1/100) :
    0 < stick d ∧ stick d < 1 := by
  unfold stick
  constructor
  · linarith only [pow_bound d hd hb 2]
  · linarith only [pow_pos hd 2]

def stress (d : ℝ) (hd : 0 < d) (hb : d ≤ 1/100) : Params where
  h := 1-d/10
  g := 1-d/100
  r := 1-d^3
  b := 1-d
  k := (1-stick d*(1-d))*(1-stick d)/(9*stick d)
  v := 1
  p := 3/2
  y := 1/8
  hh := by linarith
  hH := by linarith
  hg := by linarith
  hG := by linarith
  hr := by linarith only [pow_bound d hd hb 3]
  hR := by linarith only [pow_pos hd 3]
  hb := by linarith
  hB := by linarith
  hk := by
    obtain ⟨a,b⟩ := sticky d hd hb
    have e : 0 < 1-stick d*(1-d) := by linarith only [b,mul_pos a hd]
    exact div_pos (mul_pos e (sub_pos.mpr b)) (by positivity)
  hv := one_pos
  hp := by norm_num
  hy := by norm_num

theorem stress_margin (d : ℝ) (hd : 0 < d) (hb : d ≤ 1/100) :
    let m := stress d hd hb
    3/2 + 1/(20*d) < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y := by
  let m := stress d hd hb
  have hk := m.hk
  change 3/2 + 1/(20*d) < 3/2 + (1-(1-d/100))*(1-(1-d))/(m.k*(1+1))* (1/8)
  apply add_lt_add_right
  have e : m.k < d^3/80 := by
    change (1-stick d*(1-d))*(1-stick d)/(9*stick d) < _
    rw [div_lt_iff₀ (mul_pos (by norm_num) (sticky d hd hb).1),← sub_pos]
    rw [show d^3/80*(9*stick d)-(1-stick d*(1-d))*(1-stick d) =
        d^3*(10-8*d-d^2)/800 by unfold stick; ring]
    have hh : 0 < 10-8*d-d^2 := by linarith only [hb,pow_bound d hd hb 2]
    positivity
  field_simp
  linarith only [e]

theorem stress_split (d : ℝ) (hd : 0 < d) (hb : d ≤ 1/100) :
    let m := stress d hd hb
    m.GTP ∧ m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4 := by
  let m := stress d hd hb
  have hgt : m.GTP := by
    unfold GTP
    exact lt_trans (show 1 < (3:ℝ)/2+1/(20*d) by
      linarith only [show 0 < 1/(20*d) by positivity]) (stress_margin d hd hb)
  have e := pow_bound d hd hb
  have ha := (sticky d hd hb).1
  have hq : m.b < m.prodLag := by
    rw [← sub_pos, show m.prodLag-m.b =
      d*(890+d-1000*d^2+110*d^3-d^4)/1000 by simp only [prodLag,m,stress]; ring]
    have hx : 0 < 890+d-1000*d^2+110*d^3-d^4 := by
      linarith only [hd,e 2,e 4,pow_pos hd 3]
    positivity
  let u := 3*d^2/400
  refine ⟨hgt, m.explosive_below hgt hq (show 0 < u by unfold u; positivity)
    (by unfold u; linarith only [e 2]) ?_ ?_⟩
  · have hx : 0 < 1304000-43606900*d-64591210*d^2+11082690*d^3+6502981*d^4-
        863390*d^5+14310*d^6-81*d^7 := by
      linarith only [hb,e 2,e 5,e 7,pow_pos hd 3,pow_pos hd 4,pow_pos hd 6]
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [mul_zero,← neg_pos,show -(stick d*m.J u) =
      d^4*(1304000-43606900*d-64591210*d^2+11082690*d^3+6502981*d^4-
        863390*d^5+14310*d^6-81*d^7)/3600000000 by
        simp only [J,C2,S,T,prodLag,pairs,q0,cK,cD,D,A,B,m,stress,u]
        field_simp
        unfold stick
        ring]
    positivity
  · have hx : 0 < 66900-1244190*d-10033690*d^2-138481*d^3+1001290*d^4-
        14310*d^5+81*d^6 := by
      linarith only [hb,e 2,e 3,e 5,pow_pos hd 4,pow_pos hd 6]
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [mul_zero,← neg_pos,show -(stick d*m.K u) =
      d^5*(66900-1244190*d-10033690*d^2-138481*d^3+1001290*d^4-
        14310*d^5+81*d^6)/3600000000 by
        simp only [K,S,prodLag,pairs,q0,cK,cD,D,A,B,m,stress,u]
        field_simp
        unfold stick
        ring]
    positivity


/-- No finite constant ceiling on the long-run response can suffice uniformly,
even with p=1.5, y=0.125, v=1, theta=8 and b arbitrarily close to 1. -/
theorem unbounded_response (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : Params) (α : ℝ), 0 < α ∧ α < 1 ∧ m.b > 1-ε ∧ m.b ≥ 99/100 ∧
      m.k = (1-α*m.b)*(1-α)/(α*(1+8*m.v)) ∧ m.v = 1 ∧ m.p = 3/2 ∧ m.y = 1/8 ∧
      T < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y ∧ m.GTP ∧
      m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4 := by
  let d := min (min (1/100 : ℝ) (ε/2)) (1/(20*(|T|+1)))
  have hd : 0 < d := by unfold d; positivity
  have hb : d ≤ 1/100 := (min_le_left _ _).trans (min_le_left _ _)
  have hf : d ≤ ε/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hl : d ≤ 1/(20*(|T|+1)) := min_le_right _ _
  have ht : T < 3/2+1/(20*d) := by
    have hx : |T|+1 ≤ 1/(20*d) := by
      rw [le_div_iff₀ (by positivity)] at hl ⊢
      linarith only [hl]
    linarith only [le_abs_self T,hx]
  refine ⟨stress d hd hb,stick d,(sticky d hd hb).1,(sticky d hd hb).2,?_,?_,?_,
    rfl,rfl,rfl,ht.trans (stress_margin d hd hb),stress_split d hd hb⟩
  · change 1-d > 1-ε
    linarith
  · change 1-d ≥ 99/100
    linarith
  · simp only [stress]
    ring

end
end BLP.Params
