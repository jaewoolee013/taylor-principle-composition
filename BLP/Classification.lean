import BLP.Disk
import BLP.Threshold
import BLP.Angle
import BLP.Unit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Exactness of the paper's extra test. A continuous half-turn tracks
multiplicities. In the low-β region the imaginary part changes sign in
only one direction. This rules out cancelling negative-axis crossings. -/
namespace BLP.Params
noncomputable section
open Real
variable (m : Params)

private theorem phase (h : m.GTP) (hc : m.Clear) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ π = ((m.inside:ℝ)-3)*π ∧
    ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧ (m.circleValue t).re = r*cos (θ t) ∧
      (m.circleValue t).im = r*sin (θ t) := by
  obtain ⟨θ,ht,h0,he,hz⟩ := m.angle h hc
  refine ⟨θ,ht,h0,he,fun t => ?_⟩
  obtain ⟨r,hr,hi⟩ := hz t
  exact ⟨r,hr, by simp [circleValue, hi], by simp [circleValue, hi]⟩

theorem strict_of_pass (h : m.GTP) (hp : m.Pass) : m.Strict := by
  have hc := m.pass_clear h hp
  refine ⟨hc,?_⟩
  obtain ⟨θ,ht,h0,he,hz⟩ := m.phase h hc
  have no (t : ℝ) (hs : sin (θ t) = 0) (hn : cos (θ t) = -1) : False := by
    obtain ⟨r,hr,hre,him⟩ := hz t
    rw [hs,mul_zero] at him
    have hpos := m.pass_positive h hp t him
    rw [hn] at hre
    linarith
  rcases lt_trichotomy m.inside 3 with hl | heq | hg
  · have ht₂ : (m.inside:ℝ) ≤ 2 := by exact_mod_cast (show m.inside ≤ 2 by omega)
    have hend : θ π ≤ -π := by rw [he]; nlinarith [Real.pi_pos]
    obtain ⟨t,_,heq⟩ := intermediate_value_Icc' pi_pos.le ht.continuousOn
      (show -π ∈ Set.Icc (θ π) (θ 0) from ⟨hend,by linarith [pi_pos]⟩)
    exact (no t (by simp [heq]) (by simp [heq])).elim
  · exact heq
  · have ht₄ : (4:ℝ) ≤ m.inside := by exact_mod_cast (show 4 ≤ m.inside by omega)
    have hend : π ≤ θ π := by rw [he]; nlinarith [Real.pi_pos]
    obtain ⟨t,_,heq⟩ := intermediate_value_Icc pi_pos.le ht.continuousOn
      (show π ∈ Set.Icc (θ 0) (θ π) from ⟨by linarith [pi_pos],hend⟩)
    exact (no t (by simp [heq]) (by simp [heq])).elim

private theorem inc_arg {x t : ℝ} (hx : 0 ≤ x) (hxt : x < t) (ht : t ≤ π) :
    1-cos x < 1-cos t :=
  sub_lt_sub_left (strictAntiOn_cos ⟨hx, hxt.le.trans ht⟩ ⟨hx.trans hxt.le, ht⟩ hxt) 1

private theorem zero_angle (hb : m.b < m.prodLag) (θ : ℝ → ℝ)
    (ht : Continuous θ) (h0 : θ 0 = 0) (he : θ π = 0)
    (hi : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ sin x * m.J (1-cos x) = r*sin (θ x))
    (t : ℝ) (ht₁ : 0 < t) (ht₂ : t < π) (hj : m.J (1-cos t) = 0) : θ t = 0 := by
  rcases lt_trichotomy (θ t) 0 with hn | h | hp
  · obtain ⟨v,hl,hu⟩ := exists_between (show max (θ t) (-π) < 0 by
      exact max_lt hn (neg_neg_of_pos pi_pos))
    obtain ⟨x,⟨hx,hx'⟩,hθ⟩ := intermediate_value_Ioo ht₂.le ht.continuousOn
      (show v ∈ Set.Ioo (θ t) (θ π) from ⟨(max_lt_iff.mp hl).1, by rwa [he]⟩)
    obtain ⟨r,hr,hs⟩ := hi x
    rw [hθ] at hs
    have hJ := m.increasing_J hb (sub_nonneg.mpr (cos_le_one t)) (inc_arg ht₁.le hx hx'.le)
    rw [hj] at hJ
    have hp := mul_pos (sin_pos_of_pos_of_lt_pi (ht₁.trans hx) hx') hJ
    have hn' := mul_neg_of_pos_of_neg hr (sin_neg_of_neg_of_neg_pi_lt hu (max_lt_iff.mp hl).2)
    linarith only [hs,hp,hn']
  · exact h
  · obtain ⟨v,hl,hu⟩ := exists_between (show 0 < min (θ t) π from lt_min hp pi_pos)
    obtain ⟨x,⟨hx,hx'⟩,hθ⟩ := intermediate_value_Ioo ht₁.le ht.continuousOn
      (show v ∈ Set.Ioo (θ 0) (θ t) from ⟨by rwa [h0],(lt_min_iff.mp hu).1⟩)
    obtain ⟨r,hr,hs⟩ := hi x
    rw [hθ] at hs
    have hJ := m.increasing_J hb (sub_nonneg.mpr (cos_le_one x)) (inc_arg hx.le hx' ht₂.le)
    rw [hj] at hJ
    have hn := mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi hx (hx'.trans ht₂)) hJ
    have hp' := mul_pos hr (sin_pos_of_pos_of_lt_pi hl (lt_min_iff.mp hu).2)
    linarith only [hs,hn,hp']

theorem pass_of_strict (h : m.GTP) (hs : m.Strict) : m.Pass := by
  rcases le_or_gt m.prodLag m.b with hb | hb
  · exact m.product_test h hb
  obtain ⟨θ,ht,h0,he,hz⟩ := m.phase h hs.1
  rw [hs.2] at he
  norm_num at he
  have hi (x : ℝ) : ∃ r : ℝ, 0 < r ∧ sin x * m.J (1-cos x) = r*sin (θ x) := by
    obtain ⟨r,hr,_,him⟩ := hz x
    exact ⟨r,hr,(m.circle_im x).symm.trans him⟩
  intro u hu hu' hj
  let t := arccos (1-u)
  have ht₁ : 0 < t := arccos_pos.mpr (by linarith)
  have ht₂ : t < π := arccos_lt_pi.mpr (by linarith)
  have hc : 1-cos t = u := by
    rw [show cos t = 1-u from cos_arccos (by linarith) (by linarith)]
    ring
  have hθ := m.zero_angle hb θ ht h0 he hi t ht₁ ht₂ (by rwa [hc])
  obtain ⟨r,hr,hs',_⟩ := hz t
  rw [circle_re,hc,hj,mul_zero,add_zero,hθ,cos_zero,mul_one] at hs'
  rwa [hs']

/-- The reverse implication in WP 152 §3.2.4, on the Taylor region. -/
theorem classify (h : m.GTP) : m.Strict ↔ m.Pass :=
  ⟨m.pass_of_strict h, m.strict_of_pass h⟩

theorem product_strict (h : m.GTP) (hb : m.prodLag ≤ m.b) : m.Strict :=
  m.strict_of_pass h (m.product_test h hb)

theorem two_impossible (h : m.GTP) (hc : m.Clear) : m.inside ≠ 2 := by
  intro he
  obtain ⟨θ,_,_,he',hz⟩ := m.phase h hc
  obtain ⟨r,hr,hr',_⟩ := hz π
  rw [he] at he'
  norm_num at he'
  rw [he'] at hr'
  norm_num at hr'
  linarith only [hr,hr',m.minus_pos]

end
end BLP.Params
