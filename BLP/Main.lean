import BLP.Count
import BLP.Jump
import BLP.Real
import BLP.Forecast

/-! The headline theorem. No spectral hypothesis and no hypothesis of
invertibility or of the existence of a solution is required. -/
namespace BLP.Params
noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory

theorem jump_unique (m : Params) (h : m.GTP) : m.JumpUnique := by
  obtain ⟨z,hz,hf⟩ := m.exterior h
  obtain ⟨w,hw,_,hd,hc⟩ := m.partner h z hz hf
  exact m.unique_of_pair z w hz hw hf hd hc

/-- Dallas WP 152 §3.2.4, for the original real system (1)–(3).
Same filtered space, inputs and three initial lags. The two equilibria need
only have uniformly bounded first absolute moments. -/
theorem no_indeterminacy (m : Params) (h : m.GTP)
    {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {Y P R Y' P' R' d u e : Series Ω}
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hx : m.RealEquilibrium μ G Y P R d u e)
    (hy : m.RealEquilibrium μ G Y' P' R' d u e)
    (hb : FirstMoments μ Y P R) (hb' : FirstMoments μ Y' P' R')
    (hY : Y 0 =ᵐ[μ] Y' 0) (hP : P 0 =ᵐ[μ] P' 0) (hR : R 0 =ᵐ[μ] R' 0) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = Y' t ω ∧ P t ω = P' t ω ∧ R t ω = R' t ω :=
  (m.jump_unique h).real_equilibria hg hG hx hy hb hb' hY hP hR

end
end BLP.Params
