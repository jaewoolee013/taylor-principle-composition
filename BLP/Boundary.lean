import BLP.ExistFailure
import BLP.Unit

/-!
# Bounded real paths at a unit-circle boundary

Under GTP the two unit roots are distinct and nonreal, and at least
one root lies in the open disk. Their three independent directions are
bounded. Lag projection is injective, hence bijective. Some histories
support bounded paths that do not converge to zero.
-/

namespace BLP.Params
noncomputable section
open Module Polynomial
open scoped Classical
variable (m : BLP.Params)

private theorem boundary_invariant : ∀ x ∈ m.boundedPart,
    m.transition.mulVecLin x ∈ m.boundedPart := by
  rintro x ⟨C,hC⟩
  refine ⟨C, fun n => ?_⟩
  have h := hC (n+1)
  rwa [pow_succ, mul_apply_eq_comp] at h

private def boundedMap : End ℂ m.boundedPart :=
  m.transition.mulVecLin.restrict m.boundary_invariant

private theorem bounded_eigen {z : ℂ} (hz : ‖z‖ ≤ 1) (hf : m.F z = 0) :
    z ∈ m.boundedMap.charpoly.roots := by
  obtain ⟨v,hv,he⟩ := (m.mode_iff z).mpr hf
  rw [modelStep_iff, forcing_zero, add_zero] at he
  have ht : m.transition.mulVecLin v = z • v := by rw [Matrix.mulVecLin_apply, he]
  have hb : v ∈ m.boundedPart := by
    refine ⟨‖v‖,fun n => ?_⟩
    have hp : (m.transition.mulVecLin^n) v = (z^n) • v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ht, smul_smul, pow_succ]
    rw [hp, norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ (norm_nonneg z) hz)
  rw [mem_roots m.boundedMap.charpoly_monic.ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  let w : m.boundedPart := ⟨v,hb⟩
  apply End.hasEigenvalue_of_hasEigenvector (x := w)
  refine ⟨End.mem_eigenspace_iff.mpr ?_, fun hw => hv (congrArg Subtype.val hw)⟩
  apply Subtype.ext
  exact ht

private theorem nonreal_pair (h : m.GTP) {z : ℂ} (hz : ‖z‖ = 1) (hf : m.F z = 0) :
    z ≠ (starRingEnd ℂ) z := by
  intro he
  obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp he.symm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hz
  rcases hz with rfl | rfl
  · have hp := m.gtp_iff.mp h
    rw [Complex.ofReal_one] at hf
    rw [hf, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · have hp := m.minus_pos
    rw [Complex.ofReal_neg, Complex.ofReal_one] at hf
    rw [circleValue, Complex.exp_pi_mul_I, hf, zero_div, Complex.zero_re] at hp
    exact lt_irrefl _ hp

private theorem lower_bound (h : m.GTP) (hb : ¬m.Clear) :
    3 ≤ finrank ℂ m.boundedPart := by
  have hi := (m.inside_bounds h).1
  change 0 < m.inside at hi
  unfold inside at hi
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp hi
  rw [Multiset.mem_filter,m.root_iff_eval] at ha
  unfold Clear at hb
  push Not at hb
  obtain ⟨z,hz,hf⟩ := hb
  let w := (starRingEnd ℂ) z
  have hw : ‖w‖ = 1 := (Complex.norm_conj z).trans hz
  have hfw : m.F w = 0 := by
    have hh := congrArg (starRingEnd ℂ) hf
    simpa only [w, F, map_add, map_sub, map_mul, map_one, map_pow, map_zero,
      Complex.conj_ofReal] using hh
  have hzw : z ≠ w := m.nonreal_pair h hz hf
  have haz : a ≠ z := fun he => ha.2.ne ((congrArg norm he).trans hz)
  have haw : a ≠ w := fun he => ha.2.ne ((congrArg norm he).trans hw)
  let s : Finset ℂ := {a,z,w}
  have hcard : s.card = 3 := by simp [s,haz,haw,hzw]
  have hsub : s ⊆ m.boundedMap.charpoly.roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset]
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact m.bounded_eigen ha.2.le ha.1
    · exact m.bounded_eigen hz.le hf
    · exact m.bounded_eigen hw.le hfw
  calc
    3 = s.card := hcard.symm
    _ ≤ m.boundedMap.charpoly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ m.boundedMap.charpoly.roots.card := Multiset.toFinset_card_le _
    _ = finrank ℂ m.boundedPart := by
      rw [← (IsAlgClosed.splits m.boundedMap.charpoly).natDegree_eq_card_roots,
        LinearMap.charpoly_natDegree]

private def traj (v : State) (n : ℕ) : State := (m.transition.mulVecLin^n) v

private theorem traj_zero (v : State) : m.traj v 0 = v := by
  rw [traj,pow_zero,one_apply_eq_self]

private theorem traj_step (v : State) (n : ℕ) : m.ModelStep (m.traj v n) (m.traj v (n+1)) 0 0 0 := by
  rw [modelStep_iff,forcing_zero,add_zero]
  unfold traj
  rw [pow_succ',mul_apply_eq_comp,Matrix.mulVecLin_apply]

private theorem traj_bound (v : m.boundedPart) : ∃ C : ℝ, ∀ n i, ‖m.traj v n i‖ ≤ C := by
  obtain ⟨C,hC⟩ := v.property
  exact ⟨C,fun n i => (norm_le_pi_norm _ i).trans (hC n)⟩

theorem bounded_projection_injective (h : m.GTP) :
    Function.Injective (lagProjection.domRestrict m.boundedPart) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hz (i : Fin 3) : (v : State) (i.castAdd 2) = 0 := congrFun hv i
  have hj := m.jump_unique h (m.traj v) (m.traj_bound v) (m.traj_step v)
  rw [traj_zero] at hj
  obtain ⟨h₃,h₄⟩ := hj (hz 0) (hz 1) (hz 2)
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · exact h₃
  · exact h₄

theorem boundary_dimension (h : m.GTP) (hb : ¬m.Clear) :
    finrank ℂ m.boundedPart = 3 := by
  have hi := LinearMap.finrank_le_finrank_of_injective (m.bounded_projection_injective h)
  rw [Module.finrank_pi,Fintype.card_fin] at hi
  exact le_antisymm hi (m.lower_bound h hb)

theorem boundary_projection_bijective (h : m.GTP) (hb : ¬m.Clear) :
    Function.Bijective (lagProjection.domRestrict m.boundedPart) := by
  have hi := m.bounded_projection_injective h
  have hd : finrank ℂ m.boundedPart = finrank ℂ (Fin 3 → ℂ) := by
    rw [m.boundary_dimension h hb, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

private theorem real_traj_step {s t : State} (h : m.ModelStep s t 0 0 0) :
    m.RealStep (fun i => (s i).re) (fun i => (t i).re) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hdiv (z : ℂ) : (z/(1-m.h)).re = z.re/(1-m.h) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  refine ⟨congrArg Complex.re h1, congrArg Complex.re h2, ?_, ?_, ?_⟩
  · simpa [Complex.mul_re] using congrArg Complex.re h3
  · simpa only [add_zero, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hdiv] using congrArg Complex.re h4
  · simpa [Complex.mul_re] using congrArg Complex.re h5

/-- Every real history still admits one and only one bounded deterministic
path at the GTP boundary. This does not assert convergence. -/
theorem boundary_unique_real (h : m.GTP) (hb : ¬m.Clear) (l : Fin 3 → ℝ) :
    ∃! x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧ (∃ C : ℝ, ∀ n i, |x n i| ≤ C) := by
  obtain ⟨v,hv⟩ := (m.boundary_projection_bijective h hb).2 (fun i => (l i : ℂ))
  let x : ℕ → RealState := fun n i => (m.traj v n i).re
  have hx n : m.RealStep (x n) (x (n+1)) := m.real_traj_step (m.traj_step v n)
  have hl (i : Fin 3) : x 0 (i.castAdd 2) = l i := by
    have hi : (v : State) (i.castAdd 2) = (l i : ℂ) := congrFun hv i
    unfold x
    rw [traj_zero,hi,Complex.ofReal_re]
  obtain ⟨C,hC⟩ := m.traj_bound v
  have hu (n : ℕ) (i : Fin 5) : |x n i| ≤ C := (Complex.abs_re_le_norm _).trans (hC n i)
  refine ⟨x,⟨hx,hl,C,hu⟩,?_⟩
  rintro y ⟨hy,hly,D,hD⟩
  have he (i : Fin 3) : liftState (y 0) (i.castAdd 2) = liftState (x 0) (i.castAdd 2) := by
    simp [liftState, hly, hl]
  have hd : ∃ B : ℝ, ∀ n i, ‖liftState (y n) i - liftState (x n) i‖ ≤ B := by
    refine ⟨D+C,fun n i => (norm_sub_le _ _).trans ?_⟩
    simpa only [liftState, Complex.norm_real, Real.norm_eq_abs] using add_le_add (hD n i) (hu n i)
  have heq := (m.jump_unique h).path
    (x := fun n => liftState (y n)) (y := fun n => liftState (x n))
    (d := fun _ => 0) (u := fun _ => 0) (e := fun _ => 0)
    (fun n => (m.real_step_iff _ _).mp (hy n))
    (fun n => (m.real_step_iff _ _).mp (hx n)) hd ⟨he 0,he 1,he 2⟩
  funext n i
  exact Complex.ofReal_inj.mp (congrFun (heq n) i)

private theorem unit_real_lower {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1/2 ≤ |(z^n).re| := by
  by_cases h : 1/2 ≤ |(z^N).re|
  · exact ⟨N,le_rfl,h⟩
  · refine ⟨N+N,by omega,?_⟩
    have hs := Complex.normSq_eq_norm_sq (z^N)
    rw [Complex.normSq_apply,norm_pow,hz,one_pow,one_pow] at hs
    have hq := mul_self_lt_mul_self (abs_nonneg _) (lt_of_not_ge h)
    rw [abs_mul_abs_self] at hq
    rw [pow_add,Complex.mul_re]
    apply le_trans _ (neg_le_abs _)
    linarith only [hs,hq]

/-- A concrete nondecay certificate. Normalize a unit eigenmode to have
one component equal to 1 at date zero, then take its real part. At least
one of dates N and 2N has absolute value ≥ 1/2 in that component. -/
theorem boundary_persistent (hb : ¬m.Clear) :
    ∃ x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∃ C : ℝ, ∀ n i, |x n i| ≤ C) ∧
      (∃ i : Fin 5, x 0 i = 1 ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1/2 ≤ |x n i|) := by
  unfold Clear at hb
  push Not at hb
  obtain ⟨z,hz,hf⟩ := hb
  obtain ⟨v,hv,he⟩ := (m.mode_iff z).mpr hf
  rw [modelStep_iff, forcing_zero, add_zero] at he
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  let w := (v i)⁻¹ • v
  have hw : m.transition.mulVecLin w = z • w := by
    unfold w
    rw [map_smul, Matrix.mulVecLin_apply, ← he, smul_comm]
  have hw₀ : w i = 1 := by
    unfold w
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  have hp (n : ℕ) : m.traj w n = z^n • w := by
    unfold traj
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, pow_succ]
  let x : ℕ → RealState := fun n j => (m.traj w n j).re
  have xi (n : ℕ) : x n i = (z^n).re := by
    unfold x
    rw [hp, Pi.smul_apply, smul_eq_mul, hw₀, mul_one]
  refine ⟨x,fun n => m.real_traj_step (m.traj_step w n),⟨‖w‖,?_⟩,i,?_,?_⟩
  · intro n j
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_le_pi_norm _ j).trans
    rw [hp, norm_smul, norm_pow, hz, one_pow, one_mul]
  · rw [xi, pow_zero, Complex.one_re]
  · intro N
    obtain ⟨n,hn,hl⟩ := unit_real_lower hz N
    exact ⟨n,hn,by rwa [xi]⟩

open Filter Topology

/-- Mere boundedness at the boundary does not imply decay to zero. -/
theorem boundary_not_tendsto (hb : ¬m.Clear) :
    ∃ x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∃ C : ℝ, ∀ n i, |x n i| ≤ C) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  obtain ⟨x,hx,hb',i,_,hp⟩ := m.boundary_persistent hb
  refine ⟨x,hx,hb',?_⟩
  intro ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ht) (1/2) (by norm_num))
  obtain ⟨n,hn,hl⟩ := hp N
  have he := hN n hn
  rw [dist_zero_right] at he
  have hle := norm_le_pi_norm (x n) i
  rw [Real.norm_eq_abs] at hle
  exact hl.not_gt (hle.trans_lt he)

end
end BLP.Params
