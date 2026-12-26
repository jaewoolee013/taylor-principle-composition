import BLP.ExistReal
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# An explicit real history with no bounded solution in the one-root case

The restriction to the invariant space of bounded orbits has only
nonexpanding roots, with algebraic multiplicity at most that of the full
transition. When there is just one interior root and none on the unit
circle, this restriction is scalar. Initial output and inflation lags
both equal to zero then force the policy rate lag to vanish as well.
-/

namespace BLP.Params
noncomputable section
open Module Polynomial
open scoped Classical

private theorem restriction_roots_le (T : End ℂ State) (U : Submodule ℂ State)
    (hU : ∀ x ∈ U, T x ∈ U) :
    (T.restrict hU).charpoly.roots ≤ T.charpoly.roots := by
  rw [Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq, ← Submodule.finrank_map_subtype_eq U]
  apply Submodule.finrank_mono
  rw [End.maxGenEigenspace, End.genEigenspace_restrict]
  exact Submodule.map_comap_le _ _

variable (m : BLP.Params)

/-- Initial states whose entire deterministic homogeneous orbit is bounded. -/
def boundedPart : Submodule ℂ State where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖(m.transition.mulVecLin^n) x‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨C,hx⟩ ⟨D,hy⟩
    refine ⟨C+D, fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  smul_mem' := by
    rintro a x ⟨C,hx⟩
    refine ⟨‖a‖*C, fun n => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg a)

private theorem bounded_invariant : ∀ x ∈ m.boundedPart,
    m.transition.mulVecLin x ∈ m.boundedPart := by
  rintro x ⟨C,hC⟩
  refine ⟨C, fun n => ?_⟩
  have h := hC (n+1)
  rwa [pow_succ, mul_apply_eq_comp] at h

private def onBounded : End ℂ m.boundedPart :=
  m.transition.mulVecLin.restrict m.bounded_invariant

private theorem bounded_roots_le :
    m.onBounded.charpoly.roots ≤ m.transition.charpoly.roots := by
  rw [← Matrix.charpoly_mulVecLin]
  exact restriction_roots_le _ _ m.bounded_invariant

private theorem bounded_root_norm (z : ℂ) (hz : z ∈ m.onBounded.charpoly.roots) :
    ‖z‖ ≤ 1 := by
  rw [mem_roots m.onBounded.charpoly_monic.ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : m.transition.mulVecLin (v : State) = z • (v : State) :=
    congrArg (fun w : m.boundedPart => (w : State)) hv.apply_eq_smul
  have hn : (v : State) ≠ 0 := fun h => hv.2 (Submodule.coe_eq_zero.mp h)
  obtain ⟨C,hC⟩ := v.property
  have hp (n : ℕ) : (m.transition.mulVecLin^n) (v : State) = (z^n) • (v : State) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  by_contra! hgt
  obtain ⟨n,hl⟩ := pow_unbounded_of_one_lt (C/‖(v : State)‖) hgt
  have h := hC n
  rw [hp, norm_smul, norm_pow] at h
  exact h.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hl)

theorem bounded_dimension (hc : m.Clear) : finrank ℂ m.boundedPart = m.inside := by
  apply le_antisymm
  · have hs : (m.onBounded.charpoly.roots.filter (fun z => ‖z‖ < 1)) =
        m.onBounded.charpoly.roots := by
      apply Multiset.filter_eq_self.mpr
      intro z hz
      refine lt_of_le_of_ne (m.bounded_root_norm z hz) ?_
      intro he
      exact hc z he ((m.root_iff_eval z).mp (Multiset.mem_of_le m.bounded_roots_le hz))
    have h := Multiset.card_le_card (Multiset.filter_le_filter
      (fun z : ℂ => ‖z‖ < 1) m.bounded_roots_le)
    rw [hs, ← (IsAlgClosed.splits m.onBounded.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree] at h
    exact h
  · rw [← m.stable_dimension]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨r,hr,h₁,hd⟩ := m.stable_decay
    obtain ⟨C,hC,hb⟩ := hd x hx
    exact ⟨C, fun n => (hb n).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hr.le h₁.le))⟩

private theorem first_in_bounded {x : ℕ → State}
    (hx : ∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0)
    (hb : ∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) : x 0 ∈ m.boundedPart := by
  obtain ⟨C,hC⟩ := hb
  have hC' := (norm_nonneg _).trans (hC 0 0)
  refine ⟨C, fun n => ?_⟩
  have ht : (m.transition.mulVecLin^n) (x 0) = x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hx n
      rw [modelStep_iff, forcing_zero, add_zero] at hs
      rw [pow_succ', mul_apply_eq_comp, ih, Matrix.mulVecLin_apply, hs]
  rw [ht]
  exact (pi_norm_le_iff_of_nonneg hC').mpr (hC n)

/-- All bounded paths in the one-root regime have a scalar first step.
The proof does not need to choose or approximate the stable root. -/
private theorem scalar_step (hc : m.Clear) (hi : m.inside = 1)
    {x : ℕ → State} (hx : ∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0)
    (hb : ∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) : ∃ a : ℂ, x 1 = a • x 0 := by
  obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    ((m.bounded_dimension hc).trans hi) m.onBounded
  let v : m.boundedPart := ⟨x 0, m.first_in_bounded hx hb⟩
  have hv : m.onBounded v = a • v := by rw [ha, LinearMap.smul_apply, LinearMap.id_apply]
  have hs := hx 0
  rw [modelStep_iff, forcing_zero, add_zero] at hs
  refine ⟨a, ?_⟩
  rw [show x 1 = m.transition.mulVec (x 0) from hs]
  exact congrArg (fun w : m.boundedPart => (w : State)) hv

/-- With one interior root and no boundary root, a nonzero policy lag
against zero output and inflation lags is inconsistent with boundedness. -/
theorem no_bounded_policy_lag (hc : m.Clear) (hi : m.inside = 1)
    {x : ℕ → State} (hx : ∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0)
    (hb : ∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C)
    (hy : x 0 0 = 0) (hp : x 0 1 = 0) : x 0 2 = 0 := by
  obtain ⟨a,ha⟩ := m.scalar_step hc hi hx hb
  have hh := hx 0
  change m.ModelStep (x 0) (x 1) 0 0 0 at hh
  rw [ha] at hh
  obtain ⟨hY,hP,hIS,_,hR⟩ := hh
  simp only [Pi.smul_apply, smul_eq_mul, hy, hp, mul_zero] at hY hP
  have hgap : 1-(m.h : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr m.hH).ne'
  simp only [Pi.smul_apply, smul_eq_mul, hY.symm, hP.symm, hy, mul_zero,
    add_zero, sub_zero, zero_sub, zero_eq_neg] at hIS
  have hr₀ := (mul_eq_zero.mp hIS).resolve_left hgap
  simp only [Pi.smul_apply, smul_eq_mul, hY.symm, hP.symm, mul_zero, add_zero, hr₀] at hR
  exact (mul_eq_zero.mp hR.symm).resolve_left (Complex.ofReal_ne_zero.mpr m.hr.ne')

theorem real_policy_lag_failure (hc : m.Clear) (hi : m.inside = 1) (R : ℝ) (hR : R ≠ 0) :
    ¬ ∃ x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      x 0 0 = 0 ∧ x 0 1 = 0 ∧ x 0 2 = R ∧ (∃ C : ℝ, ∀ n i, |x n i| ≤ C) := by
  rintro ⟨x,hx,h₀,h₁,h₂,C,hC⟩
  have he := m.no_bounded_policy_lag hc hi (x := fun n => liftState (x n))
    (fun n => (m.real_step_iff _ _).mp (hx n))
    ⟨C, fun n i => by simpa only [liftState, Complex.norm_real, Real.norm_eq_abs] using hC n i⟩
    (by simp [liftState,h₀]) (by simp [liftState,h₁])
  simp only [liftState,h₂,Complex.ofReal_eq_zero] at he
  exact hR he

/-- In the (1,0,4) regime, (0,0,1) is a specific missing real history. -/
theorem not_all_real_histories (hc : m.Clear) (hi : m.inside = 1) :
    ¬ ∀ l : Fin 3 → ℝ, ∃ x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧ (∃ C : ℝ, ∀ n i, |x n i| ≤ C) := by
  intro h
  obtain ⟨x,hx,hl,hb⟩ := h ![0,0,1]
  exact m.real_policy_lag_failure hc hi 1 one_ne_zero ⟨x,hx,hl 0,hl 1,hl 2,hb⟩

end
end BLP.Params
