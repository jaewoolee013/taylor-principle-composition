import BLP.Disk
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The stable spectral subspace and geometric bounds

A finite sum of maximal generalized eigenspaces has dimension equal to
the sum of the algebraic multiplicities. For every fixed real r strictly
between the stable spectral radii and 1, its orbits are O(r^n).
-/

namespace BLP.Params
noncomputable section
open Module
open scoped Classical

private theorem finite_spectrum_dimension (T : End ℂ State) (s : Finset ℂ) :
    finrank ℂ ↥(s.sup T.maxGenEigenspace) =
      ∑ z ∈ s, T.charpoly.rootMultiplicity z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    have hd : Disjoint (T.maxGenEigenspace z) (s.sup T.maxGenEigenspace) := by
      rw [Finset.sup_eq_iSup]
      exact T.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set ℂ)) hz
    have hf := Submodule.finrank_sup_add_finrank_inf_eq
      (T.maxGenEigenspace z) (s.sup T.maxGenEigenspace)
    rw [disjoint_iff.mp hd, LinearMap.finrank_maxGenEigenspace_eq, ih] at hf
    rw [Finset.sup_insert, Finset.sum_insert hz]
    simpa using hf

private def geomSpace (T : End ℂ State) (r : ℝ) : Submodule ℂ State where
  carrier := {x | ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(T^n) x‖ ≤ C*r^n}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC,hx⟩ ⟨D,hD,hy⟩
    refine ⟨C+D, add_nonneg hC hD, fun n => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  smul_mem' := by
    rintro a x ⟨C,hC,hx⟩
    refine ⟨‖a‖*C, mul_nonneg (norm_nonneg _) hC, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg a)

private theorem gen_bound (T : End ℂ State) {a : ℂ} {r : ℝ} (ha : ‖a‖ < r) :
    T.maxGenEigenspace a ≤ geomSpace T r := by
  intro x hx
  obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace a x).mp hx
  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hk
    exact hk.symm ▸ (geomSpace T r).zero_mem
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp] at hk
    obtain ⟨C,_,hC⟩ := ih hk
    let D := max ‖x‖ (C/(r-‖a‖))
    have hD : ‖x‖ ≤ D := le_max_left _ _
    have hCD : C + ‖a‖*D ≤ r*D := by
      have hle : C/(r-‖a‖) ≤ D := le_max_right _ _
      rw [div_le_iff₀ (sub_pos.mpr ha)] at hle
      linarith only [hle]
    have hr := (norm_nonneg a).trans ha.le
    refine ⟨D, (norm_nonneg _).trans hD, fun n => ?_⟩
    induction n with
    | zero => simpa using hD
    | succ n hn =>
      have he : (T^(n+1)) x = (T^n) ((T - a • (1 : End ℂ State)) x) + a • (T^n) x := by
        rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, map_sub, map_smul, sub_add_cancel]
      rw [he]
      calc
        _ ≤ ‖(T^n) ((T - a • (1 : End ℂ State)) x)‖ + ‖a • (T^n) x‖ := norm_add_le _ _
        _ ≤ C*r^n + ‖a‖*(D*r^n) := by
          rw [norm_smul]
          exact add_le_add (hC n) (mul_le_mul_of_nonneg_left hn (norm_nonneg a))
        _ = (C + ‖a‖*D)*r^n := by ring
        _ ≤ (r*D)*r^n := mul_le_mul_of_nonneg_right hCD (pow_nonneg hr _)
        _ = D*r^(n+1) := by ring

private theorem common_rate (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a ∈ s, ‖a‖ < r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,hr',hs'⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    have ha := hs a (Finset.mem_insert_self _ _)
    obtain ⟨r',h₁,h₂⟩ := exists_between ha
    refine ⟨max r r', hr.trans_le (le_max_left _ _), max_lt hr' h₂, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hmem
    · exact h₁.trans_le (le_max_right _ _)
    · exact (hs' z hmem).trans_le (le_max_left _ _)

variable (m : BLP.Params)

private def innerSpectrum : Finset ℂ :=
  (m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1)).toFinset

/-- Direct sum of the stable generalized eigenspaces, without any
assumption of diagonalizability. -/
def stablePart : Submodule ℂ State :=
  m.innerSpectrum.sup (End.maxGenEigenspace m.transition.mulVecLin)

theorem stable_dimension : finrank ℂ m.stablePart = m.inside := by
  rw [stablePart, finite_spectrum_dimension]
  unfold inside innerSpectrum
  rw [← Multiset.toFinset_sum_count_eq (m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1))]
  apply Finset.sum_congr rfl
  intro a ha
  have ht := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  rw [Matrix.charpoly_mulVecLin, Multiset.count_filter, ite_eq_left ht, Polynomial.count_roots]

/-- A common rate smaller than 1 works for all vectors of the stable part.
The leading constant is allowed to depend on the vector. -/
theorem stable_decay :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ m.stablePart, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ‖(m.transition.mulVecLin^n) x‖ ≤ C*r^n := by
  have hs : ∀ a ∈ m.innerSpectrum, ‖a‖ < 1 :=
    fun _ ha => (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  obtain ⟨r,hr,hr',ha⟩ := common_rate m.innerSpectrum hs
  refine ⟨r,hr,hr',?_⟩
  show m.stablePart ≤ geomSpace m.transition.mulVecLin r
  exact Finset.sup_le (fun a h => gen_bound _ (ha a h))

end
end BLP.Params
