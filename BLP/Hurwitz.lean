import BLP.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A closed half-plane necessary condition. No regularity, simplicity or
strict-stability provisos. We factor over ℝ by extracting a zero over ℂ. -/
noncomputable section
open Polynomial

namespace BLP

private def Good (p : ℝ[X]) : Prop :=
  0 ≤ p.coeff 1 ∧ 0 ≤ p.coeff 2 ∧ p.coeff 0 * p.coeff 3 ≤ p.coeff 1 * p.coeff 2

private theorem add_factor (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (q : ℝ[X]) (hq : 0 < q.coeff 0) (hg : Good q) :
    Good ((C a + C b * X + C c * X^2) * q) := by
  rcases hg with ⟨h1,h2,h3⟩
  unfold Good
  simp only [add_mul, mul_assoc, sq, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul]
  refine ⟨by positivity, by positivity, ?_⟩
  have hi := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
  nlinarith only [hi, show 0 ≤ a*b*(q.coeff 1)^2 by positivity,
    show 0 ≤ b^2*q.coeff 0*q.coeff 1 by positivity,
    show 0 ≤ b*c*(q.coeff 0)^2 by positivity]

private theorem extract_factor (p : ℝ[X]) (h : 0 < p.natDegree)
    (hz : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) (hp : 0 < p.coeff 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      0 < (C a + C b * X + C c * X^2).natDegree ∧ C a + C b * X + C c * X^2 ∣ p := by
  obtain ⟨z,he⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (natDegree_pos_iff_degree_pos.mp h).ne'
  have hs := hz z he
  by_cases hi : z.im = 0
  · have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [hi])
    rw [← hzr, show (z.re : ℂ) = algebraMap ℝ ℂ z.re from rfl,
      aeval_algebraMap_apply] at he
    have hz0 : p.eval z.re = 0 := (algebraMap ℝ ℂ).injective (by simpa using he)
    have hne : z.re ≠ 0 := by
      intro hh
      rw [hh] at hz0
      exact hp.ne' (by rwa [coeff_zero_eq_eval_zero])
    refine ⟨-z.re, 1, 0, neg_pos.mpr (lt_of_le_of_ne hs hne), by norm_num,
      le_rfl, ?_, ?_⟩
    · rw [show C (-z.re) + C (1:ℝ) * X + C 0 * X^2 = X - C z.re by simp [sub_eq_add_neg, add_comm]]
      simp
    · rw [show C (-z.re) + C (1:ℝ) * X + C 0 * X^2 = X - C z.re by simp [sub_eq_add_neg, add_comm]]
      exact dvd_iff_isRoot.mpr hz0
  · have hne : z ≠ 0 := by intro e; exact hi (by rw [e]; rfl)
    refine ⟨‖z‖^2, -(2*z.re), 1, by positivity, by linarith, by norm_num, ?_, ?_⟩
    · rw [show C (‖z‖^2) + C (-(2*z.re)) * X + C (1:ℝ) * X^2 =
        C (1:ℝ) * X^2 + C (-(2*z.re)) * X + C (‖z‖^2) by ring,
        natDegree_quadratic one_ne_zero]
      norm_num
    · convert p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero he hi using 1
      simp only [map_one, map_neg]; ring

private theorem good_of_left (p : ℝ[X]) (hp : 0 < p.coeff 0)
    (hz : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) : Good p := by
  by_cases ht : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero ht]
    simp [Good, coeff_C]
  obtain ⟨a,b,c,ha,hb,hc,hdeg,q,hq⟩ := extract_factor p (Nat.pos_of_ne_zero ht) hz hp
  have h0 : p ≠ 0 := by intro h; simp [h] at hp
  have hne : q ≠ 0 := by intro h; simp [h] at hq; contradiction
  have hlt : q.natDegree < p.natDegree := by
    rw [hq,natDegree_mul (by intro h; simp [h] at hq; contradiction) hne]
    omega
  have hqp : 0 < q.coeff 0 := by
    rw [hq,mul_coeff_zero] at hp
    simp at hp
    exact pos_of_mul_pos_right hp ha.le
  have hqs (z : ℂ) (he : aeval z q = 0) : z.re ≤ 0 := hz z (by rw [hq,map_mul,he,mul_zero])
  exact hq.symm ▸ add_factor a b c ha hb hc q hqp (good_of_left q hqp hqs)
termination_by p.natDegree

/-- The first two restrictions we use from closed left half-plane stability. -/
theorem closed_left (p : ℝ[X]) (hp : 0 < p.coeff 0)
    (hz : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) :
    0 ≤ p.coeff 2 ∧ p.coeff 0 * p.coeff 3 ≤ p.coeff 1 * p.coeff 2 :=
  (good_of_left p hp hz).2

end BLP
