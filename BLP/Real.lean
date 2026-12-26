import BLP.Probability

/-!
# Original real-valued equations

Endogenous series are indexed from the initial lag, so X (t+1) is the value
observed at date t. The three shock series start at date 0, with no shift.
-/

namespace BLP.Params
noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω]
abbrev Series (Ω : Type*) := ℕ → Ω → ℝ

/-- At each date, the initial lag and all observations through the current date
are known. It suffices to require the lag and current observation directly. -/
structure Observed (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (X : Series Ω) : Prop where
  integrable : ∀ i, Integrable (X i) μ
  lag : ∀ t, AEStronglyMeasurable[G t] (X t) μ
  now : ∀ t, AEStronglyMeasurable[G t] (X (t+1)) μ

/-- The three equations in §2, with conditional expectations under μ. -/
structure RealEquilibrium (m : BLP.Params) (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (Y P R d u e : Series Ω) : Prop where
  output : Observed μ G Y
  inflation : Observed μ G P
  rate : Observed μ G R
  law : ∀ t, ∀ᵐ ω ∂μ,
    Y (t+1) ω - m.h*Y t ω =
      (μ[Y (t+2) | G t] ω - m.h*Y (t+1) ω) -
        (1-m.h)*(R (t+1) ω - μ[P (t+2) | G t] ω) + d t ω ∧
    P (t+1) ω - m.g*P t ω =
      m.b*(μ[P (t+2) | G t] ω - m.g*P (t+1) ω) +
        m.k*(m.v*Y (t+1) ω + (Y (t+1) ω - m.h*Y t ω)/(1-m.h)) + u t ω ∧
    R (t+1) ω = m.r*R t ω + (1-m.r)*(m.p*P (t+1) ω + m.y*Y (t+1) ω) + e t ω

/-- Uniform first moments for output, inflation and the nominal rate. -/
def FirstMoments (μ : Measure Ω) (Y P R : Series Ω) : Prop :=
  ∃ C : ℝ, ∀ i,
    (∫ ω, |Y i ω| ∂μ) ≤ C ∧ (∫ ω, |P i ω| ∂μ) ≤ C ∧ (∫ ω, |R i ω| ∂μ) ≤ C

private def cx (X : Series Ω) (t : ℕ) (ω : Ω) : ℂ := X t ω
private def stateOf (Y P R : Series Ω) : Process Ω :=
  fun t => ![cx Y t, cx P t, cx R t, cx Y (t+1), cx P (t+1)]

variable {m : BLP.Params} {μ : Measure Ω} {G : ℕ → MeasurableSpace Ω}
  {Y P R Y' P' R' d u e : Series Ω}

private theorem cx_condExp {X : Series Ω} (hx : Observed μ G X) (t : ℕ) :
    ∀ᵐ ω ∂μ, μ[cx X (t+2) | G t] ω = (μ[X (t+2) | G t] ω : ℂ) :=
  (ContinuousLinearMap.comp_condExp_comm (m := G t)
    (hx.integrable (t+2)) Complex.ofRealCLM).symm

private theorem complexify (h : m.RealEquilibrium μ G Y P R d u e) :
    m.RationalPath μ G (stateOf Y P R) (cx d) (cx u) (cx e) := by
  constructor
  · intro t i
    fin_cases i
    · exact Complex.ofRealCLM.integrable_comp (h.output.integrable t)
    · exact Complex.ofRealCLM.integrable_comp (h.inflation.integrable t)
    · exact Complex.ofRealCLM.integrable_comp (h.rate.integrable t)
    · exact Complex.ofRealCLM.integrable_comp (h.output.integrable (t+1))
    · exact Complex.ofRealCLM.integrable_comp (h.inflation.integrable (t+1))
  · intro t i
    fin_cases i
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.output.lag t)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.inflation.lag t)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.rate.lag t)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.output.now t)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.inflation.now t)
  · intro t
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (h.rate.now t)
  · intro t
    filter_upwards [h.law t, cx_condExp h.output t, cx_condExp h.inflation t] with ω hl hy hp
    obtain ⟨his,hpc,hr⟩ := hl
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · simp [anticipated,stateOf,hy,hp,cx]
      exact_mod_cast his
    · simp [anticipated,stateOf,hp,cx]
      exact_mod_cast hpc
    · simp [anticipated,stateOf,cx]
      exact_mod_cast hr

private theorem moment_bound (h : FirstMoments μ Y P R) :
    UniformL1 μ (stateOf Y P R) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun t i => ?_⟩
  fin_cases i <;> simp [stateOf,cx]
  · exact (hC t).1
  · exact (hC t).2.1
  · exact (hC t).2.2
  · exact (hC (t+1)).1
  · exact (hC (t+1)).2.1

/-- Real-valued rational-expectations uniqueness. The assumption on the
exogenous inputs is equality of the inputs used in the two systems. -/
theorem JumpUnique.real_equilibria [IsProbabilityMeasure μ] (hj : m.JumpUnique)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (h : m.RealEquilibrium μ G Y P R d u e)
    (h' : m.RealEquilibrium μ G Y' P' R' d u e)
    (hb : FirstMoments μ Y P R) (hb' : FirstMoments μ Y' P' R')
    (hY : Y 0 =ᵐ[μ] Y' 0) (hP : P 0 =ᵐ[μ] P' 0) (hR : R 0 =ᵐ[μ] R' 0) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = Y' t ω ∧ P t ω = P' t ω ∧ R t ω = R' t ω := by
  have hl (i : Fin 5) (hi : i.val < 3) :
      stateOf Y P R 0 i =ᵐ[μ] stateOf Y' P' R' 0 i := by
    fin_cases i
    · exact hY.fun_comp Complex.ofReal
    · exact hP.fun_comp Complex.ofReal
    · exact hR.fun_comp Complex.ofReal
    · contradiction
    · contradiction
  filter_upwards [hj.rational hg hG (complexify h) (complexify h')
    (moment_bound hb) (moment_bound hb') hl] with ω hw
  exact fun t => ⟨Complex.ofReal_injective (hw t 0),
    Complex.ofReal_injective (hw t 1), Complex.ofReal_injective (hw t 2)⟩

end
end BLP.Params
