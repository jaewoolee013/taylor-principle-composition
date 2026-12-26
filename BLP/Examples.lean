import BLP.Stochastic

/-!
# Non-vacuity and a decaying family

The first case uses zero lags and inputs. The second family chooses a
deterministic geometric path and computes its supporting demand and markup
shocks. Its policy innovations are identically zero. This is not a general
existence theorem for arbitrary preassigned inputs.
-/

namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] (m : BLP.Params)
  (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω)

/-- A deterministic series, with initial value a and ratio r. -/
def geometric (a r : ℝ) : Series Ω := fun t _ => a * r^t

private theorem observed_const (f : ℕ → ℝ) :
    Observed μ G (fun i _ => f i) where
  integrable _ := integrable_const _
  lag _ := stronglyMeasurable_const.aestronglyMeasurable
  now _ := stronglyMeasurable_const.aestronglyMeasurable

/-- A real equilibrium exists with zero initial lags and zero shocks. -/
theorem zero_equilibrium :
    m.RealEquilibrium μ G 0 0 0 0 0 0 ∧ FirstMoments μ 0 0 0 := by
  have hz : Observed μ G 0 := observed_const μ G (fun _ => 0)
  refine ⟨⟨hz,hz,hz,?_⟩, ⟨0,?_⟩⟩
  · intro t
    refine Eventually.of_forall fun ω => ?_
    simp
  · intro t
    simp

theorem geometric_ar (hG : ∀ t, G t ≤ M) (a r : ℝ) :
    ARMean μ G (geometric a r) r where
  integrable _ := integrable_const _
  known _ := stronglyMeasurable_const.aestronglyMeasurable
  ar t := by
    refine Eventually.of_forall fun ω => ?_
    unfold geometric
    rw [condExp_const (hG t), pow_succ]
    ring

private theorem geometric_bound (a r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    (∫ ω, |geometric a r n ω| ∂μ) ≤ |a| := by
  simp [geometric,abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ hr hr')

theorem geometric_moments (a b c r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    FirstMoments μ (geometric a r) (geometric b r) (geometric c r) := by
  refine ⟨|a|+|b|+|c|, fun t => ?_⟩
  exact ⟨(geometric_bound μ a r hr hr' t).trans (by linarith [abs_nonneg b, abs_nonneg c]),
    (geometric_bound μ b r hr hr' t).trans (by linarith [abs_nonneg a, abs_nonneg c]),
    (geometric_bound μ c r hr hr' t).trans (by linarith [abs_nonneg a, abs_nonneg b])⟩

/-- Shock levels obtained by solving the two private-sector equations. -/
def demandLevel (a b c r : ℝ) : ℝ :=
  a*r-m.h*a - ((a*r^2-m.h*(a*r))-(1-m.h)*(c*r-b*r^2))

def markupLevel (a b r : ℝ) : ℝ :=
  b*r-m.g*b - m.b*(b*r^2-m.g*(b*r)) - m.k*(m.v*(a*r)+(a*r-m.h*a)/(1-m.h))

theorem geometric_equilibrium (hG : ∀ t, G t ≤ M) (a b c r : ℝ)
    (hc : c*r = m.r*c + (1-m.r)*(m.p*b*r + m.y*a*r)) :
    m.RealEquilibrium μ G (geometric a r) (geometric b r) (geometric c r)
      (geometric (m.demandLevel a b c r) r) (geometric (m.markupLevel a b r) r) 0 := by
  refine ⟨observed_const μ G _, observed_const μ G _, observed_const μ G _, ?_⟩
  intro t
  refine Eventually.of_forall fun ω => ?_
  unfold geometric demandLevel markupLevel
  simp only [condExp_const (hG t), Pi.zero_apply, pow_add, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · simp only [div_eq_mul_inv]
    ring
  · linear_combination r^t * hc

/-- Nonzero output and inflation at the initial lag and all observation dates.
Their decay ratio belongs to (ρ,1). Both supports satisfy ARMean by
geometric_ar, and there is no policy innovation. -/
theorem nonzero_equilibrium (hG : ∀ t, G t ≤ M) :
    ∃ Y P R d u : Series Ω, ∃ r : ℝ, m.r < r ∧ r < 1 ∧
      m.RealEquilibrium μ G Y P R d u 0 ∧ FirstMoments μ Y P R ∧
      ARMean μ G d r ∧ ARMean μ G u r ∧ ∀ t ω, 0 < Y t ω ∧ 0 < P t ω := by
  let r := (1+m.r)/2
  let c := 2*r*(m.p+m.y)
  have hr : m.r < r := by unfold r; linarith [m.hR]
  have hr' : r < 1 := by unfold r; linarith [m.hR]
  have hr0 := m.hr.trans hr
  refine ⟨geometric 1 r, geometric 1 r, geometric c r, geometric (m.demandLevel 1 1 c r) r,
    geometric (m.markupLevel 1 1 r) r, r, hr, hr',
    m.geometric_equilibrium μ G hG 1 1 c r ?_, geometric_moments μ 1 1 c r hr0.le hr'.le,
    geometric_ar μ G hG _ _, geometric_ar μ G hG _ _, ?_⟩
  · unfold c r
    ring
  · intro t ω
    unfold geometric
    exact ⟨mul_pos one_pos (pow_pos hr0 t), mul_pos one_pos (pow_pos hr0 t)⟩

end
end BLP.Params
