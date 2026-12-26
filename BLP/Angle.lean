import BLP.Partner
import BLP.Model
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A real-valued phase for the half-circle test

For each root a inside the disk, z-a = z (1-a/z). Outside the closed disk,
z-a = -a (1-z/a). Both parenthesized corrections are in the open right
half-plane along the unit circle. After normalizing by the value at 1,
the constant factors disappear. The summed correction is exactly zero
at both real endpoints by conjugate symmetry, including multiplicities.
-/

namespace BLP.Params
noncomputable section
open Polynomial

private def circleZ (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

private theorem cz_norm (t : ℝ) : ‖circleZ t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
private theorem cz_ne (t : ℝ) : circleZ t ≠ 0 := Complex.exp_ne_zero _
private theorem cz_zero : circleZ 0 = 1 := by simp [circleZ]

private def Phase (w : ℂ) (s : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * circleZ s

private theorem phase_mul {u v : ℂ} {p q : ℝ} (hu : Phase u p) (hv : Phase v q) :
    Phase (u*v) (p+q) := by
  obtain ⟨r,hr,rfl⟩ := hu
  obtain ⟨s,hs,rfl⟩ := hv
  refine ⟨r*s, mul_pos hr hs, ?_⟩
  simp only [circleZ, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private theorem phase_div {u v : ℂ} {p q : ℝ} (hu : Phase u p) (hv : Phase v q) :
    Phase (u/v) (p-q) := by
  obtain ⟨r,hr,rfl⟩ := hu
  obtain ⟨s,hs,rfl⟩ := hv
  refine ⟨r/s, div_pos hr hs, ?_⟩
  simp only [circleZ, Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    div_mul_div_comm]

private theorem phase_arg {u : ℂ} (hp : 0 < u.re) : Phase u u.arg := by
  have hu : u ≠ 0 := by intro he; simp [he] at hp
  exact ⟨‖u‖, norm_pos_iff.mpr hu, (Complex.norm_mul_exp_arg_mul_I u).symm⟩

private theorem phase_z (t : ℝ) : Phase (circleZ t) t :=
  ⟨1, one_pos, by simp⟩

private theorem phase_real (r : ℝ) (hr : 0 < r) : Phase r 0 :=
  ⟨r, hr, by rw [cz_zero, mul_one]⟩

private def correction (a : ℂ) (t : ℝ) : ℂ :=
  if ‖a‖ < 1 then 1-a/circleZ t else 1-circleZ t/a

private theorem corr_pos {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    0 < (correction a t).re := by
  have haux (z : ℂ) (hz : ‖z‖ < 1) : 0 < (1-z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (lt_of_le_of_lt (Complex.re_le_norm z) hz)
  unfold correction
  split
  · rename_i hi
    apply haux
    rwa [norm_div, cz_norm, div_one]
  · rename_i ho
    have hout : 1 < ‖a‖ := lt_of_le_of_ne (le_of_not_gt ho) ha.symm
    apply haux
    rw [norm_div, cz_norm, div_lt_one (lt_trans one_pos hout)]
    exact hout

private theorem corr_cont {a : ℂ} (ha : ‖a‖ ≠ 1) :
    Continuous (fun t => (correction a t).arg) := by
  have hz : Continuous circleZ := by unfold circleZ; fun_prop
  have hc : Continuous (fun t => correction a t) := by
    by_cases hi : ‖a‖ < 1
    · simp only [correction, ite_eq_left hi]
      exact continuous_const.sub (continuous_const.div hz cz_ne)
    · simp only [correction, ite_eq_right hi]
      exact continuous_const.sub (hz.div_const a)
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
    (Or.inl (corr_pos ha t)))).comp hc.continuousAt

private theorem phase_factor {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    Phase ((circleZ t-a)/(1-a))
      ((if ‖a‖ < 1 then t else 0)+((correction a t).arg-(correction a 0).arg)) := by
  have hc := phase_div (phase_arg (corr_pos ha t)) (phase_arg (corr_pos ha 0))
  by_cases hi : ‖a‖ < 1
  · rw [ite_eq_left hi, show (circleZ t-a)/(1-a) =
        circleZ t*(correction a t / correction a 0) by
      simp only [correction, ite_eq_left hi, cz_zero, div_one]
      rw [← mul_div_assoc, mul_sub, mul_one, mul_div_cancel₀ _ (cz_ne t)]]
    exact phase_mul (phase_z t) hc
  · have hout : 1 < ‖a‖ := lt_of_le_of_ne (le_of_not_gt hi) ha.symm
    have hn := norm_pos_iff.mp (lt_trans one_pos hout)
    rw [ite_eq_right hi, zero_add, show (circleZ t-a)/(1-a) =
        correction a t / correction a 0 by
      simp only [correction, ite_eq_right hi, cz_zero]
      rw [← mul_div_mul_left (1-circleZ t/a) (1-1/a) (neg_ne_zero.mpr hn)]
      congr 1 <;> field_simp <;> ring]
    exact hc

private def corrSum (S : Multiset ℂ) (t : ℝ) :=
  (S.map fun a => (correction a t).arg).sum

private theorem sum_cont (S : Multiset ℂ) (hs : ∀ a ∈ S, ‖a‖ ≠ 1) :
    Continuous (fun t => corrSum S t) := by
  induction S using Multiset.induction_on with
  | empty => simp [corrSum, continuous_const]
  | @cons a S ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hs' : ∀ a ∈ S, ‖a‖ ≠ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    simp only [corrSum, Multiset.map_cons, Multiset.sum_cons]
    exact (corr_cont ha).add (ih hs')

private theorem sum_fixed (S : Multiset ℂ) (hs : ∀ a ∈ S, ‖a‖ ≠ 1)
    (hsym : S.map (starRingEnd ℂ) = S) (t : ℝ) (ht : (starRingEnd ℂ) (circleZ t) = circleZ t) :
    corrSum S t = 0 := by
  have hc (a : ℂ) : correction ((starRingEnd ℂ) a) t =
      (starRingEnd ℂ) (correction a t) := by
    by_cases hi : ‖a‖ < 1 <;>
      simp only [correction, Complex.norm_conj, hi, ite_true, ite_false, map_sub, map_one,
        map_div₀, ht]
  have hzero : corrSum S t = -corrSum S t := by
    calc
      corrSum S t = corrSum (S.map (starRingEnd ℂ)) t := by rw [hsym]
      _ = (S.map fun a => -(correction a t).arg).sum := by
        unfold corrSum
        rw [Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro a ha
        have hn : (correction a t).arg ≠ Real.pi := by
          intro he
          exact (corr_pos (hs a ha) t).not_gt (Complex.arg_eq_pi_iff.mp he).1
        simp only [Function.comp_apply, hc, Complex.arg_conj, ite_eq_right hn]
      _ = -corrSum S t := Multiset.sum_map_neg
  linarith

private theorem phase_product (S : Multiset ℂ) (hs : ∀ a ∈ S, ‖a‖ ≠ 1) (t : ℝ) :
    Phase ((S.map fun a => circleZ t-a).prod / (S.map fun a => 1-a).prod)
      (((S.filter fun a => ‖a‖ < 1).card : ℝ) * t + (corrSum S t - corrSum S 0)) := by
  induction S using Multiset.induction_on with
  | empty => simpa [corrSum] using phase_real 1 one_pos
  | @cons a S ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hs' : ∀ a ∈ S, ‖a‖ ≠ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hprod := phase_mul (phase_factor ha t) (ih hs')
    simp only [Multiset.map_cons, Multiset.prod_cons, ← div_mul_div_comm]
    convert hprod using 1
    by_cases hi : ‖a‖ < 1
    · rw [Multiset.filter_cons_of_pos (p := fun u : ℂ => ‖u‖ < 1) S hi, Multiset.card_cons, ite_eq_left hi]
      simp only [corrSum, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Multiset.filter_cons_of_neg (p := fun u : ℂ => ‖u‖ < 1) S hi, ite_eq_right hi]
      simp only [corrSum, Multiset.map_cons, Multiset.sum_cons]
      ring

variable (m : BLP.Params)

private theorem root_symmetry :
    m.transition.charpoly.roots.map (starRingEnd ℂ) = m.transition.charpoly.roots := by
  rw [← (IsAlgClosed.splits m.transition.charpoly).roots_map]
  congr 1
  apply Polynomial.funext
  intro z
  have he := Polynomial.eval_map_apply (p := m.transition.charpoly)
    (starRingEnd ℂ) ((starRingEnd ℂ) z)
  rw [Complex.conj_conj, transition_charpoly] at he
  rw [he, transition_charpoly]
  simp only [F, map_div₀, map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_conj]

private theorem no_root_on_circle (hc : ∀ z : ℂ, ‖z‖ = 1 → m.F z ≠ 0) :
    ∀ a ∈ m.transition.charpoly.roots, ‖a‖ ≠ 1 := by
  intro a ha he
  rw [mem_roots m.transition.charpoly_monic.ne_zero, IsRoot.def,
    transition_charpoly] at ha
  exact div_ne_zero (hc a he) (Complex.ofReal_ne_zero.mpr m.hb.ne') ha

private theorem ratio_prod (z : ℂ) :
    (m.transition.charpoly.roots.map fun a => z-a).prod /
      (m.transition.charpoly.roots.map fun a => 1-a).prod = m.F z / m.F 1 := by
  have hp := (IsAlgClosed.splits m.transition.charpoly).eval_eq_prod_roots_of_monic
    m.transition.charpoly_monic
  rw [← hp z, ← hp 1, transition_charpoly, transition_charpoly,
    div_div_div_comm, div_self (Complex.ofReal_ne_zero.mpr m.hb.ne'), div_one]

/-- A continuous lift on the entire real line, with the exact change in
argument along the upper half-circle. No assumption of simple roots. -/
theorem angle (h : m.GTP) (hc : ∀ z : ℂ, ‖z‖ = 1 → m.F z ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧
      θ Real.pi = (((m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1)).card : ℝ)-3)*Real.pi ∧
      ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
        m.F (Complex.exp ((t : ℂ)*Complex.I)) / (Complex.exp ((t : ℂ)*Complex.I))^3 =
          (r : ℂ) * Complex.exp ((θ t : ℂ)*Complex.I) := by
  let S := m.transition.charpoly.roots
  let n : ℝ := (S.filter (fun z => ‖z‖ < 1)).card
  have hn := m.no_root_on_circle hc
  have h₀ : corrSum S 0 = 0 := sum_fixed S hn m.root_symmetry 0 (by rw [cz_zero, map_one])
  have hπ : corrSum S Real.pi = 0 := sum_fixed S hn m.root_symmetry Real.pi (by
    rw [circleZ, Complex.exp_pi_mul_I, map_neg, map_one])
  refine ⟨fun t => (n-3)*t + corrSum S t, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul continuous_id).add (sum_cont S hn)
  · simp [h₀]
  · simp only [hπ, add_zero]; rfl
  · intro t
    have hprod := phase_product S hn t
    rw [m.ratio_prod, h₀, sub_zero] at hprod
    have hfirst : Phase (m.F 1) 0 := by
      rw [m.F_at_one]
      exact phase_real _ (m.q0_pos h)
    have hdiv : Phase ((circleZ t)^3) (3*t) := by
      have he := phase_mul (phase_z t) (phase_mul (phase_z t) (phase_z t))
      rwa [show (circleZ t)^3 = circleZ t*(circleZ t*circleZ t) by ring,
        show 3*t = t+(t+t) by ring]
    have hp := phase_div (phase_mul hfirst hprod) hdiv
    rw [mul_div_cancel₀ _ (hc 1 norm_one), zero_add] at hp
    change Phase (m.F (circleZ t) / (circleZ t)^3) ((n-3)*t + corrSum S t)
    rw [show (n-3)*t+corrSum S t = n*t+corrSum S t - 3*t by ring]
    exact hp

/-- When the open disk contains three roots, the two real endpoints
have opposite signs. This direction does not assume the Taylor principle. -/
theorem endpoint_ratio (hc : ∀ z : ℂ, ‖z‖ = 1 → m.F z ≠ 0)
    (hd : (m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1)).card = 3) :
    ∃ r : ℝ, 0 < r ∧ m.F (-1) / m.F 1 = -(r : ℂ) := by
  have hn := m.no_root_on_circle hc
  have h₀ := sum_fixed _ hn m.root_symmetry 0 (by rw [cz_zero, map_one])
  have hπ := sum_fixed _ hn m.root_symmetry Real.pi (by
    rw [circleZ, Complex.exp_pi_mul_I, map_neg, map_one])
  have hp := phase_product _ hn Real.pi
  rw [m.ratio_prod, hπ, h₀, sub_zero, add_zero, hd,
    show circleZ Real.pi = -1 from Complex.exp_pi_mul_I] at hp
  obtain ⟨r,hr,he⟩ := hp
  refine ⟨r,hr,?_⟩
  rw [he, circleZ, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  ring

end
end BLP.Params
