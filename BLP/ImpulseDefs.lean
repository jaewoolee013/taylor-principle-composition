import BLP.ExistReal
import BLP.Stochastic

namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

structure Impulse (m : Params) (a d u e : ℝ) (l : Fin 3 → ℝ) (x : ℕ → RealState) : Prop where
  initial : ∀ i : Fin 3, x 0 (i.castAdd 2) = l i
  step : ∀ n, let s := x n; let t := x (n+1)
              t 0 = s 3 ∧ t 1 = s 4 ∧
              s 3 - m.h*s 0 = (t 3 - m.h*s 3) - (1-m.h)*(t 2 - t 4) + d*a^n ∧
              s 4 - m.g*s 1 = m.b*(t 4 - m.g*s 4) +
                m.k*(m.v*s 3 + (s 3 - m.h*s 0)/(1-m.h)) + u*a^n ∧
              t 2 = m.r*s 2 + (1-m.r)*(m.p*s 4 + m.y*s 3) + e*a^n
  decay : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ n i, |x n i| ≤ C*r^n

def momentOne {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Series Ω) : Prop :=
  ∃ C : ℝ, ∀ t, (∫ ω, |X t ω| ∂μ) ≤ C

def timesSeries {Ω : Type*} (a : ℝ) (X : Series Ω) : Series Ω :=
  fun t ω => a * X t ω

end
end BLP.Params
