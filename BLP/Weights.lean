import BLP.Mix
namespace BLP.Params
noncomputable section
variable (m : Params)
set_option maxHeartbeats 2200000

theorem response_level : m.q0 =
    (1-m.h)*(1-m.r)*m.k*(m.v+1)*(m.response-1) := by
  have hv := m.hv
  have hk := m.hk
  unfold response q0 cD cK B D A
  field_simp
  ring

theorem composition {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hs : m.Strict) (h₁ : m.response ≤ (m.policyAt p y hp hy).response)
    (h₂ : m.y ≤ y) : (m.policyAt p y hp hy).Strict := by
  let n := m.policyAt p y hp hy
  have gt : 1 < m.response := m.necessary hs
  have gn : n.GTP := gt.trans_le h₁
  rcases le_or_gt m.prodLag m.b with hb|hb
  · exact n.product_strict gn hb
  by_contra hn
  have hl : m.h*m.loading < m.A-m.h := n.tilt_on_failure hb gn hn
  have hgb := sub_pos.mpr (hb.trans m.prod_bounds.2.2.1)
  have sign : 0 < (m.A-m.h)*(m.g-m.b)-m.h*(1-m.b)*(1-m.g) := by
    rw [loading,← mul_div_assoc,div_lt_iff₀ hgb] at hl
    linarith only [hl]
  have hD : m.D ≤ n.D :=
    mul_le_mul_of_nonneg_left h₂ (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hR)).le
  have hf : m.q0 ≤ n.q0 := by
    rw [m.response_level,n.response_level]
    exact mul_le_mul_of_nonneg_left (sub_le_sub h₁ (le_refl (1:ℝ)))
      (mul_pos (mul_pos (mul_pos (sub_pos.mpr m.hH) (sub_pos.mpr m.hR)) m.hk)
        (add_pos m.hv one_pos)).le
  obtain ⟨u,hu,ht,hj,hk⟩ := (n.failure_iff gn hb).mp hn
  have eq : (m.A-m.h)*(n.J u - m.J u) =
    ((m.A-m.h)*(m.g-m.b)-m.h*(1-m.b)*(1-m.g))*(n.D-m.D)+m.h*(n.q0-m.q0) := by
    rw [mix_J,mix_J]
    simp only [n,policyAt,tilt,gapE,prodLag,pairs,A,q0,cD,cK,D,B]
    ring
  have hj' : m.J u ≤ n.J u := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr m.mix_A)
    rw [eq]
    exact add_nonneg (mul_nonneg sign.le (sub_nonneg.mpr hD))
      (mul_nonneg m.hh.le (sub_nonneg.mpr hf))
  have hk' : m.K u ≤ n.K u := by
    rw [mix_K,mix_K]
    exact add_le_add hf (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add (add_le_add (le_refl m.baseCost)
        (mul_le_mul_of_nonneg_left hD m.hb.le)) (le_refl (m.k*m.A))) (le_refl (2*m.excess*u))) (by positivity))
  exact (m.failure_iff (m.necessary hs) hb).mpr ⟨u, hu, ht, hj'.trans hj, hk'.trans hk⟩ hs

end
end BLP.Params
