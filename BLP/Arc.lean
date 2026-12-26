import BLP.Results
/-! The half-circle omitted from the grid discussion is harmless. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

/- The real test is strictly positive for nonpositive cosines, whether
or not (12) holds. Here x = −cos t. -/
set_option maxHeartbeats 1000000 in
theorem left_arc (x : ℝ) (hx : 0 ≤ x) : 0 < m.K (1+x) + (1+x)*m.J (1+x) := by
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have hb := m.hb
  have hk := m.hk
  have he := sub_pos.mpr m.hH
  have hf := sub_pos.mpr m.hG
  have ht := sub_pos.mpr m.hR
  have hd := sub_pos.mpr m.hB
  obtain ⟨pq,ph,pg,pr⟩ := m.prod_bounds
  have hq := sub_pos.mpr (ph.trans m.hH)
  have hu := sub_pos.mpr ph
  have hv := sub_pos.mpr pg
  have hw := sub_pos.mpr pr
  have hn : 0 ≤ m.D := mul_nonneg (mul_nonneg he.le ht.le) m.hy
  have ha : 0 < m.A := add_pos one_pos (mul_pos he m.hv)
  have hB : 0 < m.B := add_pos_of_pos_of_nonneg hr (mul_nonneg ht.le m.hp)
  have hpair : 0 < m.pairs := by unfold pairs; positivity
  rw [show m.K (1+x) + (1+x)*m.J (1+x) =
    (1-m.b)*((1-m.prodLag) + m.h*(1-m.g) + m.g*(1-m.r) + m.r*(1-m.h)) +
    2*m.b*((m.h-m.prodLag)+m.g+m.r) + m.k*(m.A*m.B+m.h)+(1+m.b*m.g)*m.D +
    x*(1+m.b+m.b*(m.h+m.g+m.r)+m.k*m.A+m.b*m.D+
       (m.h-m.prodLag)+(m.g-m.prodLag)+(m.r-m.prodLag)+(1+m.b)*m.pairs+
       m.b*m.prodLag + m.k*m.h*m.B+m.g*m.D) +
    2*x^2*(m.b+m.pairs+(1+m.b)*m.prodLag)+4*m.prodLag*x^3 by
    unfold K J S T prodLag pairs C2 q0 cK cD; ring]
  positivity

theorem critical_arc {u : ℝ} (hj : m.J u = 0) (hk : m.K u ≤ 0) : u < 1 := by
  by_contra! hle
  have hr := m.left_arc (u-1) (sub_nonneg.mpr hle)
  rw [show 1+(u-1) = u by ring,hj,mul_zero,add_zero] at hr
  exact hr.not_ge hk

/-- Only the interval 0 < u < 1 matters. -/
theorem short_test : m.Pass ↔ ∀ u : ℝ, 0 < u → u < 1 → m.J u = 0 → 0 < m.K u := by
  constructor
  · exact fun hp u hu ht => hp u hu (by linarith)
  · intro hp u hu _ hj
    by_contra! hn
    exact (hp u hu (m.critical_arc hj hn) hj).not_ge hn

end
end BLP.Params
