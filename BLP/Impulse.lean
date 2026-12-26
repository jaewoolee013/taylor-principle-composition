import BLP.ImpulseDefs
import BLP.Necessary

/-!
# Real geometric impulse responses, including resonance

Add one scalar coordinate with law q[n+1] = a*q[n]. The upper block
feeds the vector of forcing coefficients into the unmodified model. The
extra eigenvalue increases the stable dimension by one even if a was
already an eigenvalue. No division by F(a) or by a is required.
-/

namespace BLP.Params
noncomputable section
open Module Matrix Polynomial
open scoped Classical

namespace ImpulseAux

abbrev Coord := Fin 5 ⊕ Unit
abbrev Extended := Coord → ℂ
abbrev Block := Matrix Coord Coord ℂ

private theorem finite_spectrum_dimension (T : End ℂ Extended) (s : Finset ℂ) :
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

private def geomSpace (T : End ℂ Extended) (r : ℝ) : Submodule ℂ Extended where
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

private theorem gen_bound (T : End ℂ Extended) {a : ℂ} {r : ℝ} (ha : ‖a‖ < r) :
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
      have he : (T^(n+1)) x = (T^n) ((T - a • (1 : End ℂ Extended)) x) + a • (T^n) x := by
        rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, map_sub, map_smul, sub_add_cancel]
      rw [he]
      calc
        _ ≤ ‖(T^n) ((T - a • (1 : End ℂ Extended)) x)‖ + ‖a • (T^n) x‖ := norm_add_le _ _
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

variable (M : Block)

private def innerSpectrum : Finset ℂ :=
  (M.charpoly.roots.filter (fun z => ‖z‖ < 1)).toFinset

/-- Direct sum of the stable generalized eigenspaces, without any
assumption of diagonalizability. -/
private def stablePart : Submodule ℂ Extended :=
  (innerSpectrum M).sup (End.maxGenEigenspace M.mulVecLin)

private theorem stable_dimension : finrank ℂ (stablePart M) = (M.charpoly.roots.filter (fun z => ‖z‖ < 1)).card := by
  rw [stablePart, finite_spectrum_dimension]
  unfold innerSpectrum
  rw [← Multiset.toFinset_sum_count_eq (M.charpoly.roots.filter (fun z => ‖z‖ < 1))]
  apply Finset.sum_congr rfl
  intro a ha
  have ht := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  rw [Matrix.charpoly_mulVecLin, Multiset.count_filter, ite_eq_left ht, Polynomial.count_roots]

/-- A common rate smaller than 1 works for all vectors of the stable part.
The leading constant is allowed to depend on the vector. -/
private theorem stable_decay :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ (stablePart M), ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ‖(M.mulVecLin^n) x‖ ≤ C*r^n := by
  have hs : ∀ a ∈ (innerSpectrum M), ‖a‖ < 1 :=
    fun _ ha => (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  obtain ⟨r,hr,hr',ha⟩ := common_rate (innerSpectrum M) hs
  refine ⟨r,hr,hr',?_⟩
  show (stablePart M) ≤ geomSpace M.mulVecLin r
  exact Finset.sup_le (fun a h => gen_bound _ (ha a h))

variable (m : BLP.Params) (a d u e : ℂ)

private def extendedMatrix : Block :=
  fromBlocks m.transition (replicateCol Unit (m.forcing d u e)) 0 (diagonal (fun _ : Unit => a))

private theorem stable_four (hs : m.Strict) (ha : ‖a‖ < 1) :
    finrank ℂ (stablePart (extendedMatrix m a d u e)) = 4 := by
  have he : (extendedMatrix m a d u e).charpoly = m.transition.charpoly * (X - C a) := by
    rw [extendedMatrix, charpoly_fromBlocks_zero₂₁, charpoly_diagonal]
    simp
  have hn : m.transition.charpoly * (X - C a) ≠ 0 :=
    he ▸ (extendedMatrix m a d u e).charpoly_monic.ne_zero
  rw [stable_dimension, he, roots_mul hn, roots_X_sub_C, Multiset.filter_add, Multiset.card_add]
  have hi := hs.2
  unfold inside at hi
  rw [hi]
  have hf : (({a} : Multiset ℂ).filter (fun z => ‖z‖ < 1)) = {a} :=
    Multiset.filter_eq_self.mpr (by simpa using ha)
  rw [hf, Multiset.card_singleton]

private def topFive (v : Extended) : State := fun i => v (.inl i)

private def lastOne (v : Extended) : ℂ := v (.inr ())

private def observe : Extended →ₗ[ℂ] ((Fin 3 → ℂ) × ℂ) where
  toFun v := (lagProjection (topFive v), lastOne v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem forced_scale (b : ℂ) :
    (replicateCol Unit (m.forcing d u e)) *ᵥ (fun _ => b) =
      m.forcing (d*b) (u*b) (e*b) := by
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_unique, replicateCol_apply]
  fin_cases i <;> simp [forcing] <;> ring

private theorem matrix_laws (v : Extended) :
    topFive ((extendedMatrix m a d u e).mulVecLin v) =
      m.transition *ᵥ topFive v + m.forcing (d*lastOne v) (u*lastOne v) (e*lastOne v) ∧
    lastOne ((extendedMatrix m a d u e).mulVecLin v) = a*lastOne v := by
  rw [extendedMatrix, mulVecLin_apply, fromBlocks_mulVec, ← forced_scale]
  constructor
  · rfl
  · simp [lastOne]

private def orbit (M : Block) (v : Extended) (n : ℕ) : Extended :=
  (M.mulVecLin ^ n) v

private theorem orbit_zero (v : Extended) : orbit M v 0 = v := by
  rw [orbit, pow_zero, one_apply_eq_self]

private theorem orbit_step (v : Extended) (n : ℕ) :
    orbit M v (n+1) = M.mulVecLin (orbit M v n) := by
  unfold orbit
  rw [pow_succ', mul_apply_eq_comp]

private theorem last_orbit (v : Extended) (n : ℕ) :
    lastOne (orbit (extendedMatrix m a d u e) v n) = lastOne v * a^n := by
  induction n with
  | zero => rw [orbit_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [orbit_step, (matrix_laws m a d u e _).2, ih, pow_succ]
    ring

private theorem forced_orbit (v : Extended) (n : ℕ) :
    m.ModelStep (topFive (orbit (extendedMatrix m a d u e) v n))
      (topFive (orbit (extendedMatrix m a d u e) v (n+1)))
      (d*(lastOne v*a^n)) (u*(lastOne v*a^n)) (e*(lastOne v*a^n)) := by
  rw [modelStep_iff, orbit_step, (matrix_laws m a d u e _).1, last_orbit]

private theorem injective_obs (hs : m.Strict) :
    Function.Injective (observe.domRestrict (stablePart (extendedMatrix m a d u e))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  let B := extendedMatrix m a d u e
  let x : ℕ → State := fun n => topFive (orbit B v n)
  have h₀ : x 0 = topFive v := by unfold x; rw [orbit_zero]
  have hp : lastOne v = 0 := congrArg Prod.snd hv
  have hl (i : Fin 3) : x 0 (i.castAdd 2) = 0 := by
    rw [h₀]
    exact congrFun (congrArg Prod.fst hv) i
  have hx (n : ℕ) : m.ModelStep (x n) (x (n+1)) 0 0 0 := by
    have he := forced_orbit m a d u e v n
    simp only [hp, zero_mul, mul_zero] at he
    exact he
  obtain ⟨r,hr,h₁,hd⟩ := stable_decay B
  obtain ⟨C,hC,hb⟩ := hd v v.property
  have hb' (n : ℕ) (i : Fin 5) : ‖x n i‖ ≤ C :=
    (norm_le_pi_norm (orbit B v n) (.inl i)).trans ((hb n).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hr.le h₁.le)))
  obtain ⟨h₃,h₄⟩ := m.jump_unique (m.necessary hs) x ⟨C,hb'⟩ hx (hl 0) (hl 1) (hl 2)
  have hx₀ : x 0 = 0 := by
    funext i
    fin_cases i
    · exact hl 0
    · exact hl 1
    · exact hl 2
    · exact h₃
    · exact h₄
  rw [h₀] at hx₀
  apply Subtype.ext
  funext j
  rcases j with i | ⟨⟩
  · exact congrFun hx₀ i
  · exact hp

private theorem forced_path (hs : m.Strict) (ha : ‖a‖ < 1) (l : Fin 3 → ℂ) :
    ∃ x : ℕ → State, (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧
      (∀ n, m.ModelStep (x n) (x (n+1)) (d*a^n) (u*a^n) (e*a^n)) ∧
      (∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ n i, ‖x n i‖ ≤ C*r^n) := by
  let B := extendedMatrix m a d u e
  have hdim : finrank ℂ (stablePart B) = finrank ℂ ((Fin 3 → ℂ) × ℂ) := by
    rw [show finrank ℂ (stablePart B) = 4 from stable_four m a d u e hs ha]
    simp [Module.finrank_prod]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (injective_obs m a d u e hs)
  obtain ⟨v,hv⟩ := hsur (l,1)
  have hp : lastOne v = 1 := congrArg Prod.snd hv
  refine ⟨fun n => topFive (orbit B v n), ?_, ?_, ?_⟩
  · intro i
    simp only [orbit_zero]
    exact congrFun (congrArg Prod.fst hv) i
  · intro n
    have he := forced_orbit m a d u e v n
    rw [hp, one_mul] at he
    exact he
  · obtain ⟨r,hr,h₁,hd⟩ := stable_decay B
    obtain ⟨C,hC,hb⟩ := hd v v.property
    exact ⟨C,r,hC,hr,h₁,fun n i =>
      (norm_le_pi_norm (orbit B v n) (.inl i)).trans (hb n)⟩

end ImpulseAux

/-- A negative, zero, positive or resonant persistence is allowed whenever
its modulus is strictly less than one. All histories and amplitudes are real. -/
theorem exists_impulse (m : Params) (hs : m.Strict) (a d u e : ℝ) (ha : |a| < 1)
    (l : Fin 3 → ℝ) : ∃ x : ℕ → RealState, m.Impulse a d u e l x := by
  have ha' : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨x,h₀,hx,C,r,hC,hr,hr',hb⟩ :=
    ImpulseAux.forced_path m a d u e hs ha' (fun i => (l i : ℂ))
  refine ⟨fun n i => (x n i).re, ?_, ?_, C,r,hC,hr,hr',?_⟩
  · intro i
    simp only [h₀, Complex.ofReal_re]
  · intro n
    have h := hx n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul] at h
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    have hdiv (z : ℂ) : (z/(1-m.h)).re = z.re/(1-m.h) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        div_eq_mul_inv]
    refine ⟨congrArg Complex.re h1, congrArg Complex.re h2, ?_, ?_, ?_⟩
    · simpa only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im, zero_mul, sub_zero] using congrArg Complex.re h3
    · simpa only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hdiv] using congrArg Complex.re h4
    · simpa only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im, zero_mul, sub_zero] using congrArg Complex.re h5
  · intro n i
    exact (Complex.abs_re_le_norm _).trans (hb n i)

end
end BLP.Params
