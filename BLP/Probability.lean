import BLP.Bound
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Rational expectations on a probability space

Use actual conditional expectations in (1) and (2). Test differences against
events in the current information set. Uniform bounds on unconditional first
absolute moments suffice; sample paths and their conditional forecasts need
not be uniformly bounded. No independence, Markov property, or stationarity of
the common exogenous inputs is used in the uniqueness argument.
-/
namespace BLP.Params
noncomputable section

open Matrix MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω]

/-- Entries are lagged Y, π, R and current Y, π. Thus the current R is
coordinate 2 of the next state. -/
abbrev Process (Ω : Type*) := ℕ → Fin 5 → Ω → ℂ

/-- The first three entries of next period's state are known at this date.
Only the last two entries are replaced by their conditional expectations. -/
def anticipated (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (x : Process Ω) (t : ℕ) (i : Fin 5) : Ω → ℂ :=
  if i.val < 3 then x (t+1) i else μ[x (t+1) i | G t]

/-- The probability law and increasing filtration are supplied separately.
All three additive inputs are held fixed when comparing two paths. -/
structure RationalPath (m : BLP.Params) (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (x : Process Ω) (d u e : ℕ → Ω → ℂ) : Prop where
  integrable : ∀ t i, Integrable (x t i) μ
  adapted : ∀ t i, AEStronglyMeasurable[G t] (x t i) μ
  policyKnown : ∀ t, AEStronglyMeasurable[G t] (x (t+1) 2) μ
  step : ∀ t, ∀ᵐ ω ∂μ, m.ModelStep (fun i => x t i ω)
    (fun i => anticipated μ G x t i ω) (d t ω) (u t ω) (e t ω)

/-- Uniform first absolute moments over all dates and state components. -/
def UniformL1 (μ : Measure Ω) (x : Process Ω) : Prop :=
  ∃ C : ℝ, ∀ t i, (∫ ω, ‖x t i ω‖ ∂μ) ≤ C

/-- The only uniform bound used by the more general theorem. -/
def UniformGap (μ : Measure Ω) (x y : Process Ω) : Prop :=
  ∃ C : ℝ, ∀ t i, (∫ ω, ‖x t i ω - y t i ω‖ ∂μ) ≤ C

variable {m : BLP.Params} {μ : Measure Ω} {G : ℕ → MeasurableSpace Ω}
  {x y : Process Ω} {d u e : ℕ → Ω → ℂ}

private lemma RationalPath.anticipated_integrable (hx : m.RationalPath μ G x d u e)
    (t : ℕ) (i : Fin 5) : Integrable (anticipated μ G x t i) μ := by
  unfold anticipated
  split
  · exact hx.integrable _ _
  · exact integrable_condExp

variable [IsProbabilityMeasure μ]

private lemma RationalPath.test (hx : m.RationalPath μ G x d u e)
    (hG : ∀ t, G t ≤ M) (t : ℕ) (i : Fin 5) {A : Set Ω} (ha : MeasurableSet[G t] A) :
    (∫ ω in A, anticipated μ G x t i ω ∂μ) = ∫ ω in A, x (t+1) i ω ∂μ := by
  unfold anticipated
  split
  · rfl
  · exact setIntegral_condExp (hG t) (hx.integrable _ _) ha

/-- One test event yields one ordinary state vector at every date. -/
private def tested (μ : Measure Ω) (A : Set Ω) (x y : Process Ω) (t : ℕ) : State :=
  fun i => ∫ ω in A, x t i ω - y t i ω ∂μ

omit [IsProbabilityMeasure μ] in
private lemma tested_bound (hx : m.RationalPath μ G x d u e)
    (hy : m.RationalPath μ G y d u e) (hb : UniformGap μ x y) (A : Set Ω) (t : ℕ) :
    ∃ C : ℝ, ∀ n i, ‖tested μ A x y (t+n) i‖ ≤ C := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C, fun n i => ?_⟩
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (hC (t+n) i))
  exact setIntegral_le_integral ((hx.integrable _ _).sub (hy.integrable _ _)).norm
    (Eventually.of_forall fun _ => norm_nonneg _)

private lemma tested_step (hx : m.RationalPath μ G x d u e)
    (hy : m.RationalPath μ G y d u e) (hG : ∀ t, G t ≤ M)
    (t : ℕ) {A : Set Ω} (ha : MeasurableSet[G t] A) :
    tested μ A x y (t+1) = m.transition *ᵥ tested μ A x y t := by
  funext i
  have test_next :
      tested μ A x y (t+1) i =
      ∫ ω in A, anticipated μ G x t i ω - anticipated μ G y t i ω ∂μ := by
    unfold tested
    rw [integral_sub (hx.integrable _ _).integrableOn (hy.integrable _ _).integrableOn,
      integral_sub (hx.anticipated_integrable _ _).integrableOn
        (hy.anticipated_integrable _ _).integrableOn, hx.test hG t i ha, hy.test hG t i ha]
  let f : Fin 5 → Ω → ℂ := fun j ω => m.transition i j * (x t j ω - y t j ω)
  have hi (j : Fin 5) (_ : j ∈ Finset.univ) : Integrable (f j) (μ.restrict A) :=
    (((hx.integrable t j).sub (hy.integrable t j)).const_mul _).integrableOn
  rw [test_next]
  calc
    _ = ∫ ω in A, ∑ j, f j ω ∂μ := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [hx.step t, hy.step t] with ω h₁ h₂
      exact congrFun (m.difference_step h₁ h₂) i
    _ = _ := by
      rw [integral_finsetSum _ hi]
      simp only [f, integral_const_mul]
      rfl

private lemma tested_zero (hj : m.JumpUnique)
    (hx : m.RationalPath μ G x d u e) (hy : m.RationalPath μ G y d u e)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M) (hb : UniformGap μ x y)
    (t : ℕ) (hl : ∀ i : Fin 5, i.val < 3 → x t i =ᵐ[μ] y t i)
    {A : Set Ω} (ha : MeasurableSet[G t] A) :
    ∀ i, tested μ A x y t i = 0 := by
  have hs (n : ℕ) : m.ModelStep (tested μ A x y (t+n))
      (tested μ A x y (t+(n+1))) 0 0 0 := by
    rw [modelStep_iff, forcing_zero, add_zero, ← Nat.add_assoc]
    exact tested_step hx hy hG (t+n) (hg (Nat.le_add_right t n) A ha)
  have h0 (i : Fin 5) (hi : i.val < 3) : tested μ A x y t i = 0 := by
    unfold tested
    rw [integral_sub (hx.integrable _ _).integrableOn (hy.integrable _ _).integrableOn,
      sub_eq_zero]
    exact integral_congr_ae (ae_restrict_of_ae (hl i hi))
  obtain ⟨h3,h4⟩ := hj (fun n => tested μ A x y (t+n))
    (tested_bound hx hy hb A t) hs (h0 0 (by decide)) (h0 1 (by decide)) (h0 2 (by decide))
  intro i
  fin_cases i
  · exact h0 0 (by decide)
  · exact h0 1 (by decide)
  · exact h0 2 (by decide)
  · exact h3
  · exact h4

/-- One information date. Event tests imply equality of the actual current
variables because both candidates are measurable at that date. -/
private lemma current_unique (hj : m.JumpUnique)
    (hx : m.RationalPath μ G x d u e) (hy : m.RationalPath μ G y d u e)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M) (hb : UniformGap μ x y)
    (t : ℕ) (hl : ∀ i : Fin 5, i.val < 3 → x t i =ᵐ[μ] y t i) :
    ∀ i, x t i =ᵐ[μ] y t i := by
  intro i
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (hG t)
    (fun _ _ _ => (hx.integrable t i).integrableOn)
    (fun _ _ _ => (hy.integrable t i).integrableOn) ?_ (hx.adapted t i) (hy.adapted t i)
  intro A ha _
  have hz := tested_zero hj hx hy hg hG hb t hl ha i
  unfold tested at hz
  rwa [integral_sub (hx.integrable _ _).integrableOn (hy.integrable _ _).integrableOn,
    sub_eq_zero] at hz

/-- Uniqueness for integrable rational-expectations solutions when their
*difference* has uniformly bounded first absolute moments. The conclusion
holds simultaneously for all dates and coordinates outside one null set. -/
theorem JumpUnique.rational_of_gap (hj : m.JumpUnique)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hx : m.RationalPath μ G x d u e) (hy : m.RationalPath μ G y d u e)
    (hb : UniformGap μ x y)
    (hl : ∀ i : Fin 5, i.val < 3 → x 0 i =ᵐ[μ] y 0 i) :
    ∀ᵐ ω ∂μ, ∀ t i, x t i ω = y t i ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_all_iff]
  induction t with
  | zero => exact current_unique hj hx hy hg hG hb 0 hl
  | succ t ih =>
    apply current_unique hj hx hy hg hG hb (t+1)
    intro i hi
    filter_upwards [hx.step t, hy.step t, ae_all_iff.mpr ih] with ω hs hs' heq
    have hd := m.difference_step hs hs'
    have he : (fun j => x t j ω) = (fun j => y t j ω) := funext heq
    rw [he, sub_self, Matrix.mulVec_zero, sub_eq_zero] at hd
    simpa [anticipated, hi] using congrFun hd i

omit [IsProbabilityMeasure μ] in
private lemma uniform_gap (hx : m.RationalPath μ G x d u e)
    (hy : m.RationalPath μ G y d u e) (hbx : UniformL1 μ x) (hby : UniformL1 μ y) :
    UniformGap μ x y := by
  obtain ⟨Cx,hx'⟩ := hbx
  obtain ⟨Cy,hy'⟩ := hby
  refine ⟨Cx+Cy, fun t i => ?_⟩
  have h₁ := hx.integrable t i
  have h₂ := hy.integrable t i
  calc
    _ ≤ ∫ ω, ‖x t i ω‖ + ‖y t i ω‖ ∂μ :=
      integral_mono (h₁.sub h₂).norm (h₁.norm.add h₂.norm) (fun _ => norm_sub_le _ _)
    _ ≤ Cx+Cy := by
      rw [integral_add h₁.norm h₂.norm]
      exact add_le_add (hx' t i) (hy' t i)

/-- At most one rational-expectations path with uniformly bounded first
absolute moments, on a common filtered probability space, for given initial
lags and additive inputs. This makes no assertion of existence. -/
theorem JumpUnique.rational (hj : m.JumpUnique)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hx : m.RationalPath μ G x d u e) (hy : m.RationalPath μ G y d u e)
    (hbx : UniformL1 μ x) (hby : UniformL1 μ y)
    (hl : ∀ i : Fin 5, i.val < 3 → x 0 i =ᵐ[μ] y 0 i) :
    ∀ᵐ ω ∂μ, ∀ t i, x t i ω = y t i ω :=
  hj.rational_of_gap hg hG hx hy (uniform_gap hx hy hbx hby) hl

end
end BLP.Params
