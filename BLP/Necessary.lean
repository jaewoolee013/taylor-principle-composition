import BLP.Disk
import BLP.Angle

/-!
# Necessary condition and boundary counts

The signs at −1 and 0 are unconditional. The count at an exact unit root
uses conjugate pairing and the stronger bound for the *closed* disk.
-/

namespace BLP.Params
noncomputable section
open Polynomial
variable (m : BLP.Params)

private theorem at_minus : 0 < (-m.F (-1)).re := by
  have hm : -m.F (-1) = ((2*(1+m.b)*(1+m.h)*(1+m.g)*(1+m.r) +
      m.D*(1+m.g)*(1+m.b) + m.k*(m.A+m.h)*(m.B+1) : ℝ) : ℂ) := by
    unfold F
    push_cast
    ring
  rw [hm, Complex.ofReal_re]
  have hh := m.hh
  have hg := m.hg
  have hr := m.hr
  have hb := m.hb
  have hk := m.hk
  have hv := m.hv
  have hy := m.hy
  have hp := m.hp
  have h₁ := sub_pos.mpr m.hH
  have h₂ := sub_pos.mpr m.hR
  unfold A B D
  positivity

/-- The necessary direction is independent of the sufficient angular test. -/
theorem necessary (hs : m.Strict) : m.GTP := by
  obtain ⟨r,hr,he⟩ := m.endpoint_ratio hs.1 hs.2
  rw [div_eq_iff (hs.1 1 norm_one)] at he
  have hm := m.at_minus
  rw [he, neg_mul, neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm
  exact m.gtp_iff.mpr (pos_of_mul_pos_right hm hr.le)

theorem root_iff_eval (z : ℂ) :
    z ∈ m.transition.charpoly.roots ↔ m.F z = 0 := by
  rw [mem_roots m.transition.charpoly_monic.ne_zero, IsRoot.def, transition_charpoly,
    div_eq_zero_iff, or_iff_left (Complex.ofReal_ne_zero.mpr m.hb.ne')]

private theorem real_zero (h : m.GTP) : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ m.F x = 0 := by
  let f : ℝ → ℝ := fun x => (m.F x).re
  have hc : Continuous f := by unfold f F; fun_prop
  have h₀ : f 0 < 0 := by
    have he : m.F 0 = ((-(m.h*m.g*m.r) : ℝ) : ℂ) := by
      unfold F
      push_cast
      ring
    unfold f
    rw [Complex.ofReal_zero, he, Complex.ofReal_re]
    exact neg_neg_of_pos (mul_pos (mul_pos m.hh m.hg) m.hr)
  have h₁ : 0 < f 1 := by
    unfold f
    rw [Complex.ofReal_one]
    exact m.gtp_iff.mp h
  obtain ⟨x, ⟨hx,hx'⟩, hz⟩ := intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1)
    hc.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨h₀, h₁⟩)
  refine ⟨x,hx,hx', Complex.ext hz ?_⟩
  change (m.F x).im = 0
  rw [← Complex.conj_eq_iff_im]
  simp only [F, map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal]

/-- Number on the circle, with algebraic multiplicities. -/
def onCircle : ℕ := (m.transition.charpoly.roots.filter (fun z => ‖z‖ = 1)).card

private theorem split_closed (S : Multiset ℂ) :
    (S.filter (fun z => ‖z‖ ≤ 1)).card =
      (S.filter (fun z => ‖z‖ < 1)).card + (S.filter (fun z => ‖z‖ = 1)).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    rcases lt_trichotomy ‖a‖ 1 with hi | he | ho
    · simp [hi, hi.ne, hi.le, ih]
      omega
    · simp [he, ih, add_assoc]
    · simp [ho.not_gt, ho.ne', ho.not_ge, ih]

theorem root_partition : m.inside + m.onCircle + m.outside = 5 := by
  unfold inside onCircle outside
  rw [← split_closed]
  have hh := congrArg Multiset.card (Multiset.filter_add_not
    (fun z : ℂ => 1 < ‖z‖) m.transition.charpoly.roots)
  simp only [not_lt, Multiset.card_add] at hh
  rw [add_comm, hh, ← (IsAlgClosed.splits m.transition.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem clear_iff_count : m.Clear ↔ m.onCircle = 0 := by
  unfold Clear onCircle
  rw [show ∀ n : ℕ, n = 0 ↔ ¬ 0 < n by omega, Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter, root_iff_eval, not_exists, not_and]
  exact ⟨fun h z hf hz => h z hz hf, fun h z hz hf => h z hf hz⟩

theorem strict_iff : m.Strict ↔ m.inside = 3 ∧ m.outside = 2 := by
  rw [Strict, clear_iff_count]
  have hp := m.root_partition
  omega

theorem inside_bounds (h : m.GTP) : 1 ≤ m.inside ∧ m.inside ≤ 3 := by
  obtain ⟨x,hx,hx',hf⟩ := m.real_zero h
  have hn : ‖(x : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hp : 0 < m.inside := Multiset.card_pos_iff_exists_mem.mpr
    ⟨x, Multiset.mem_filter.mpr ⟨(m.root_iff_eval x).mpr hf, hn⟩⟩
  have hc := m.closed_disk_card h
  rw [split_closed] at hc
  exact ⟨hp, (Nat.le_add_right _ _).trans hc⟩

private theorem real_unit_ne (h : m.GTP) {z : ℂ} (hz : ‖z‖ = 1) (hf : m.F z = 0) :
    (starRingEnd ℂ) z ≠ z := by
  intro he
  obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hz
  rcases hz with rfl | rfl
  · have hp := m.gtp_iff.mp h
    rw [Complex.ofReal_one] at hf
    rw [hf, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · have hp := m.at_minus
    rw [Complex.ofReal_neg, Complex.ofReal_one] at hf
    rw [hf, neg_zero, Complex.zero_re] at hp
    exact lt_irrefl _ hp

theorem boundary_ge_two (h : m.GTP) (hb : ¬ m.Clear) : 2 ≤ m.onCircle := by
  unfold Clear at hb
  push Not at hb
  obtain ⟨z,hz,hf⟩ := hb
  let S := m.transition.charpoly.roots.filter (fun z => ‖z‖ = 1)
  have hm : z ∈ S := Multiset.mem_filter.mpr ⟨(m.root_iff_eval z).mpr hf, hz⟩
  have hc : (starRingEnd ℂ) z ∈ S := by
    apply Multiset.mem_filter.mpr
    rw [m.root_iff_eval, Complex.norm_conj]
    refine ⟨?_,hz⟩
    have hh := congrArg (starRingEnd ℂ) hf
    simpa only [F, map_add, map_sub, map_mul, map_one, map_pow, map_zero,
      Complex.conj_ofReal] using hh
  change 2 ≤ S.card
  have hp : 0 < S.card := Multiset.card_pos_iff_exists_mem.mpr ⟨z,hm⟩
  by_contra! hl
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show S.card = 1 by omega)
  rw [ha, Multiset.mem_singleton] at hm hc
  exact m.real_unit_ne h hz hf (hc.trans hm.symm)

/-- Exactly one open-disk root remains at a GTP unit-circle boundary. -/
theorem one_of_boundary (h : m.GTP) (hb : ¬ m.Clear) : m.inside = 1 := by
  have hlo := (m.inside_bounds h).1
  have hb' := m.boundary_ge_two h hb
  have hc := m.closed_disk_card h
  rw [split_closed] at hc
  change m.inside + m.onCircle ≤ 3 at hc
  omega

/-- On the boundary the conjugate pair is simple, and every count is fixed. -/
theorem boundary_counts (h : m.GTP) (hb : ¬ m.Clear) :
    m.inside = 1 ∧ m.onCircle = 2 ∧ m.outside = 2 := by
  have hi := m.one_of_boundary h hb
  have hb' := m.boundary_ge_two h hb
  have ho : 2 ≤ m.outside := m.exterior_card h
  have hs := m.root_partition
  omega

end
end BLP.Params
