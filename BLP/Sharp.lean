import BLP.Envelope

/-! Constructive sharpness. When Safe fails, inflation feedback alone
can obey the Taylor principle and yield four exterior roots. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

def SamePersistence (n : Params) : Prop :=
  n.h = m.h ∧ n.g = m.g ∧ n.r = m.r ∧ n.b = m.b

def limitKA (u : ℝ) : ℝ := 2*(m.prodLag-m.b)*u - m.gapZ - (1-m.b)*m.gapE

theorem K_limit (u : ℝ) :
    m.K u = m.q0 + 2*u*(m.k*m.A - m.limitKA u + m.b*m.D) := by
  unfold K limitKA S gapZ gapE
  ring

theorem J_limit (u : ℝ) :
    m.J u = m.gapPoly u + m.limitKA u - m.k*m.A + m.k*m.h*m.B + (m.g-m.b)*m.D := by
  unfold J limitKA S T C2 q0 cD cK gapPoly gapZ gapE gapL pairs prodLag
  ring

private theorem choose {t k a : ℝ} (hk : 0 < k) (ht : k < t) (ha : 0 < a) :
    ∃ n : Params, m.SamePersistence n ∧ n.k = k ∧ n.D = 0 ∧ n.y = 0 ∧
      1 < n.p ∧ n.B = 1+a ∧ n.k*n.A = t := by
  have he := sub_pos.mpr m.hH
  have hr := sub_pos.mpr m.hR
  let v := (t-k)/(k*(1-m.h))
  let p := 1+a/(1-m.r)
  have hp : 1 < p := lt_add_of_pos_right _ (div_pos ha hr)
  have hv : 0 < v := div_pos (sub_pos.mpr ht) (mul_pos hk he)
  let n : Params := {m with v := v,k := k,p := p,y := 0,hk := hk, hp := (one_pos.trans hp).le,hv := hv,hy := le_rfl}
  refine ⟨n,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,hp,?_,?_⟩
  · simp [D,n]
  · simp only [B,n,p]
    field_simp
    ring
  · simp only [A,n,v]
    field_simp
    ring

theorem unsafe_example (h : ¬m.Safe) :
    ∃ n : Params, m.SamePersistence n ∧ n.y = 0 ∧ 1 < n.p ∧ n.GTP ∧
      n.inside = 1 ∧ n.onCircle = 0 ∧ n.outside = 4 := by
  obtain ⟨u,hu,hu',hg,hσ⟩ := m.vertex h
  change 0 < m.limitKA u at hσ
  obtain ⟨δ,hd,hd'⟩ := exists_between (show 0 < min (m.limitKA u/2) (-m.gapPoly u/2) from
    lt_min (by linarith only [hσ]) (by linarith only [hg]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  let a := δ*u/m.limitKA u
  have ha : 0 < a := div_pos (mul_pos hd hu) hσ
  have ha' : a < 1 := (div_lt_one hσ).mpr
    ((mul_lt_of_lt_one_right hd hu').trans (by linarith only [hd,h₁]))
  have he : m.limitKA u*a = δ*u := mul_div_cancel₀ _ hσ.ne'
  obtain ⟨n,hn,hk,hdn,hy,hp,hb,ht⟩ := m.choose (show 0 < δ/4 by positivity)
    (show δ/4 < m.limitKA u-δ by linarith only [hd,h₁]) ha
  have hgt : n.GTP := by simpa [GTP,hy] using hp
  refine ⟨n,hn,hy,hp,hgt,?_⟩
  obtain ⟨hh,hgg,hr,hb'⟩ := hn
  have hnb : n.b < n.prodLag := by
    unfold Safe at h
    push Not at h
    simpa only [hb',prodLag,hh,hgg,hr] using h.1
  have hl : n.limitKA u = m.limitKA u := by
    simp only [limitKA,gapZ,gapE,prodLag,pairs,hh,hgg,hr,hb']
  have hgp : n.gapPoly u = m.gapPoly u := by
    simp only [gapPoly,gapL,gapZ,gapE,prodLag,pairs,hh,hgg,hr,hb']
  have hkb : n.k*n.h*n.B < δ := by
    rw [hb]
    have hx := mul_lt_of_lt_one_right n.hk n.hH
    have hw := mul_lt_mul_of_pos_left ha' (mul_pos n.hk n.hh)
    linarith only [hx,hw,hk,hd]
  apply n.explosive_below hgt hnb hu (by linarith only [hu'])
  · rw [n.J_limit,hl,hgp,ht,hdn,mul_zero]
    linarith only [h₂,hkb]
  · have hq : n.q0 < δ*u := by
      have hl' : n.k*(n.A-n.h) < m.limitKA u := by
        linarith only [mul_pos n.hk n.hh,ht,hd]
      unfold q0 cD cK
      rw [hdn,hb]
      linarith only [he,mul_lt_mul_of_pos_right hl' ha]
    rw [n.K_limit,hl,ht,hdn,mul_zero]
    linarith only [hq,mul_pos hd hu]

/-- A criterion involving only (h,g,r,b), without quantification over
feedback, the Phillips slope, or the labour elasticity on its left. -/
theorem sharp_robustness :
    m.Safe ↔ ∀ n : Params, m.SamePersistence n → (n.Strict ↔ n.GTP) := by
  constructor
  · rintro h n ⟨hh,hg,hr,hb⟩
    apply n.safe_iff
    simpa only [Safe,gapL,gapZ,gapE,prodLag,pairs,hh,hg,hr,hb] using h
  · intro h
    by_contra hn
    obtain ⟨n,hp,_,_,hgt,hi,_⟩ := m.unsafe_example hn
    have hs := ((h n hp).mpr hgt).2
    omega

end
end BLP.Params
