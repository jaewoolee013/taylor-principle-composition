import BLP.Timing
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Two-outcome test of the innovation hypotheses

This witness uses one surprise at date 1, not repeated independent draws.
The generic result in Timing applies to either case under the stated mean
and boundedness hypotheses.
-/
namespace BLP.Params.Timing
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory ENNReal

def coin : Measure Bool := ((2:ℝ≥0∞)⁻¹) • (Measure.dirac true + Measure.dirac false)

instance coin_prob : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

@[instance_reducible] def info (t : ℕ) : MeasurableSpace Bool := if t = 0 then ⊥ else inferInstance

def draw (b : Bool) : ℝ := if b then 1 else -1

def flash (t : ℕ) : Bool → ℝ := if t = 1 then draw else 0

theorem info_mono : Monotone info := by
  intro n k hn
  by_cases hn' : n = 0
  · simp [info,hn']
  · have hk : k ≠ 0 := by omega
    simp [info,hn',hk]

theorem info_le (t : ℕ) : info t ≤ (inferInstance : MeasurableSpace Bool) := by
  by_cases ht : t = 0 <;> simp [info,ht]

private theorem coin_integrable (f : Bool → ℝ) : Integrable f coin := by
  unfold coin
  apply Integrable.smul_measure _ (by simp)
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private theorem mean_zero : (∫ b, draw b ∂coin) = 0 := by
  unfold coin
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp [draw]

theorem flash_adapted (t : ℕ) : AEStronglyMeasurable[info t] (flash t) coin := by
  by_cases ht : t = 0
  · rw [ht, show flash 0 = 0 by simp [flash]]
    exact stronglyMeasurable_const.aestronglyMeasurable
  · rw [show info t = (inferInstance : MeasurableSpace Bool) by simp [info,ht]]
    exact (measurable_of_finite _).aestronglyMeasurable

theorem flash_mean (t : ℕ) : coin[flash (t+1) | info t] =ᵐ[coin] 0 := by
  by_cases ht : t = 0
  · rw [ht, show info 0 = ⊥ by simp [info], show flash (0+1) = draw by simp [flash],
      condExp_bot, mean_zero]
    exact EventuallyEq.rfl
  · rw [show flash (t+1) = 0 by simp [flash,ht],condExp_zero]

theorem flash_bound (t : ℕ) : ∀ᵐ b ∂coin, |flash t b| ≤ 1 := by
  apply Eventually.of_forall
  intro b
  by_cases ht : t = 1 <;> cases b <;> norm_num [flash,draw,ht]

theorem flash_news : ¬ flash 1 =ᵐ[coin] 0 := by
  intro hz
  have hn : ∀ᵐ b ∂coin, False := by
    filter_upwards [hz] with b hb
    cases b <;> simp [flash,draw] at hb
  have hz₀ := ae_iff.mp hn
  rw [show {a : Bool | ¬False} = Set.univ by ext; simp, measure_univ] at hz₀
  exact one_ne_zero hz₀

theorem coin_surprises : Surprises coin info flash :=
  ⟨flash_adapted,fun t => coin_integrable (flash t),flash_mean,flash_bound,flash_news⟩

/-- The model and its conditional-mean restrictions hold, yet the printed
realised one-step lead in (18) makes the equation fail. -/
theorem coin_counterexample :
    spec.GTP ∧ spec.Strict ∧
    spec.RealEquilibrium coin info (out flash) (prices flash) (out flash) (demand flash) 0
      (policy flash) ∧
    FirstMoments coin (out flash) (prices flash) (out flash) ∧
    ARMean coin info (demand flash) 0 ∧ ARMean coin info 0 0 ∧
    (∀ t, coin[policy flash (t+1) | info t] =ᵐ[coin] 0) ∧
    ¬ ∀ᵐ ω ∂coin, coin[out flash 3 | info 0] ω =
      rhs18 (out flash 2 ω) (out flash 1 ω) (out flash 0 ω) (demand flash 0 ω) := by
  have h := coin_surprises
  refine ⟨active,strict,h.model info_mono info_le,h.moments info_mono info_le,
    h.demand_ar,?_,h.policy_mean,printed_fails h info_mono info_le⟩
  constructor
  · exact fun _ => integrable_zero _ _ _
  · exact fun _ => stronglyMeasurable_const.aestronglyMeasurable
  · intro t
    simp only [Pi.zero_apply,condExp_zero,zero_mul]
    exact EventuallyEq.rfl

end
end BLP.Params.Timing
