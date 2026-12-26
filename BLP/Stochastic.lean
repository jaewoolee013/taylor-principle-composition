import BLP.Real
import BLP.Forecast

/-!
# Deriving equation (4) with actual conditional expectations

A single information date is held fixed while the time index of the original
model advances. All three levels on the right of the model are integrable.
Only the stated conditional means of the innovations are imposed. These
restrictions are needed here for the printed forcing, not for uniqueness.
-/

namespace BLP.Params
noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℕ → MeasurableSpace Ω} {m : BLP.Params} {Y P R d u e : Series Ω}

/-- An integrable variable paired with a version of its conditional expectation. -/
private structure Pair (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (t : ℕ) (X x : Ω → ℝ) : Prop where
  int : Integrable X μ
  avg : μ[X | G t] =ᵐ[μ] x

namespace Pair
variable {t : ℕ} {X x Y y : Ω → ℝ}

private theorem self (G : ℕ → MeasurableSpace Ω) (t : ℕ) (hi : Integrable X μ) :
    Pair μ G t X (μ[X | G t]) := ⟨hi, EventuallyEq.rfl⟩

private theorem add (a : Pair μ G t X x) (b : Pair μ G t Y y) :
    Pair μ G t (fun ω => X ω + Y ω) (fun ω => x ω + y ω) :=
  ⟨a.int.add b.int, (condExp_add a.int b.int (G t)).trans (a.avg.add b.avg)⟩

private theorem sub (a : Pair μ G t X x) (b : Pair μ G t Y y) :
    Pair μ G t (fun ω => X ω - Y ω) (fun ω => x ω - y ω) :=
  ⟨a.int.sub b.int, (condExp_sub a.int b.int (G t)).trans (a.avg.sub b.avg)⟩

private theorem times (a : Pair μ G t X x) (c : ℝ) :
    Pair μ G t (fun ω => c * X ω) (fun ω => c * x ω) :=
  ⟨a.int.const_mul _, (condExp_smul c X (G t)).trans (a.avg.fun_comp (c * ·))⟩

private theorem over (a : Pair μ G t X x) (c : ℝ) :
    Pair μ G t (fun ω => X ω / c) (fun ω => x ω / c) := by
  simp only [div_eq_inv_mul]
  exact a.times _

private theorem transfer (a : Pair μ G t X x) (b : Pair μ G t Y y) (he : X =ᵐ[μ] Y) :
    x =ᵐ[μ] y :=
  a.avg.symm.trans ((condExp_congr_ae he).trans b.avg)

end Pair

variable [IsProbabilityMeasure μ]

/-- An endogenous series starts at the initial lag. -/
def endogForecast (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (X : Series Ω) (t : ℕ) (ω : Ω) (i : ℕ) : ℂ := μ[X (t+i) | G t] ω

/-- Shocks have no lag offset. -/
def shockForecast (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (X : Series Ω) (t : ℕ) (ω : Ω) (i : ℕ) : ℂ := μ[X (t+i) | G t] ω

/-- The tower property turns future equilibrium equations into one
simultaneous system of fixed-date forecasts. -/
theorem RealEquilibrium.fixed (h : m.RealEquilibrium μ G Y P R d u e)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hd : ∀ i, Integrable (d i) μ) (hu : ∀ i, Integrable (u i) μ)
    (he : ∀ i, Integrable (e i) μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, m.FixedForecast (endogForecast μ G Y t ω) (endogForecast μ G P t ω)
      (endogForecast μ G R t ω) (shockForecast μ G d t ω) (shockForecast μ G u t ω)
      (shockForecast μ G e t ω) := by
  unfold FixedForecast
  rw [ae_all_iff]
  intro n
  let i := t+n
  have hl : G t ≤ G i := hg (Nat.le_add_right t n)
  have y0 := Pair.self G t (h.output.integrable i)
  have y1 := Pair.self G t (h.output.integrable (i+1))
  have p0 := Pair.self G t (h.inflation.integrable i)
  have p1 := Pair.self G t (h.inflation.integrable (i+1))
  have r0 := Pair.self G t (h.rate.integrable i)
  have r1 := Pair.self G t (h.rate.integrable (i+1))
  have y2 : Pair μ G t (μ[Y (i+2) | G i]) (μ[Y (i+2) | G t]) :=
    ⟨integrable_condExp, condExp_condExp_of_le hl (hG i)⟩
  have p2 : Pair μ G t (μ[P (i+2) | G i]) (μ[P (i+2) | G t]) :=
    ⟨integrable_condExp, condExp_condExp_of_le hl (hG i)⟩
  have iseq := (y1.sub (y0.times m.h)).transfer
    (((y2.sub (y1.times m.h)).sub ((r1.sub p2).times (1-m.h))).add (Pair.self G t (hd i)))
    ((h.law i).mono fun _ hs => hs.1)
  have pceq := (p1.sub (p0.times m.g)).transfer
    ((((p2.sub (p1.times m.g)).times m.b).add
      (((y1.times m.v).add ((y1.sub (y0.times m.h)).over (1-m.h))).times m.k)).add
      (Pair.self G t (hu i)))
    ((h.law i).mono fun _ hs => hs.2.1)
  have treq := r1.transfer
    (((r0.times m.r).add (((p1.times m.p).add (y1.times m.y)).times (1-m.r))).add
      (Pair.self G t (he i)))
    ((h.law i).mono fun _ hs => hs.2.2)
  filter_upwards [iseq, pceq, treq] with ω a b c
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simp [stack, endogForecast, shockForecast]
    exact_mod_cast a
  · simp [stack, endogForecast, shockForecast]
    exact_mod_cast b
  · simp [stack, endogForecast, shockForecast]
    exact_mod_cast c

/-- Only the one-step conditional AR mean is needed. -/
structure ARMean (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (X : Series Ω) (r : ℝ) : Prop where
  integrable : ∀ t, Integrable (X t) μ
  known : ∀ t, AEStronglyMeasurable[G t] (X t) μ
  ar : ∀ t, μ[X (t+1) | G t] =ᵐ[μ] fun ω => r*X t ω

private theorem ARMean.forecasts {X : Series Ω} {r : ℝ} (h : ARMean μ G X r)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i, shockForecast μ G X t ω (i+1) = (r : ℂ)*shockForecast μ G X t ω i := by
  rw [ae_all_iff]
  intro i
  have h₁ := condExp_condExp_of_le (μ := μ) (f := X (t+i+1)) (hg (Nat.le_add_right t i)) (hG (t+i))
  have h₂ := condExp_congr_ae (m := G t) (h.ar (t+i))
  have h₃ := condExp_smul (μ := μ) r (X (t+i)) (G t)
  filter_upwards [h₁.symm.trans (h₂.trans h₃)] with ω hw
  unfold shockForecast
  exact_mod_cast hw

private theorem zero_forecasts (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (he : ∀ t, μ[e (t+1) | G t] =ᵐ[μ] 0) (t : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i, shockForecast μ G e t ω (i+1) = 0 := by
  rw [ae_all_iff]
  intro i
  have h₁ := condExp_condExp_of_le (μ := μ) (f := e (t+i+1)) (hg (Nat.le_add_right t i)) (hG (t+i))
  have h₂ := condExp_congr_ae (m := G t) (he (t+i))
  rw [condExp_zero] at h₂
  filter_upwards [h₁.symm.trans h₂] with ω hw
  unfold shockForecast
  exact_mod_cast hw

/-- Equation (4) as a real-valued almost-sure statement at every date t.
Use t = T−1 to recover the paper's E_{T−1}. The two terms without an
expectation on the left are the current output and its lag. -/
theorem RealEquilibrium.equation4 {rd ru : ℝ}
    (h : m.RealEquilibrium μ G Y P R d u e)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hd : ARMean μ G d rd) (hu : ARMean μ G u ru)
    (hi : ∀ t, Integrable (e t) μ) (he : ∀ t, μ[e (t+1) | G t] =ᵐ[μ] 0) (t : ℕ) :
    ∀ᵐ ω ∂μ,
      μ[Y (t+5) | G t] ω + m.wpA4*μ[Y (t+4) | G t] ω + m.wpA3*μ[Y (t+3) | G t] ω +
        m.wpA2*μ[Y (t+2) | G t] ω + m.wpA1*Y (t+1) ω + m.wpA0*Y t ω =
      m.b⁻¹*(rd-m.r)*(rd-m.g)*(1-m.b*rd)*d t ω -
        m.b⁻¹*((1-m.r)*m.p+m.r-ru)*(1-m.h)*ru^2*u t ω := by
  filter_upwards [h.fixed hg hG hd.integrable hu.integrable hi t, hd.forecasts hg hG t,
    hu.forecasts hg hG t, zero_forecasts hg hG he t,
    condExp_of_aestronglyMeasurable' (hG t) (hd.known t) (hd.integrable t),
    condExp_of_aestronglyMeasurable' (hG t) (hu.known t) (hu.integrable t),
    condExp_of_aestronglyMeasurable' (hG t) (h.output.lag t) (h.output.integrable t),
    condExp_of_aestronglyMeasurable' (hG t) (h.output.now t) (h.output.integrable (t+1))]
    with ω hx hdf huf hef hd0 hu0 hlag hnow
  have eq := hx.equation4 rd ru hdf huf hef
  unfold wpOutput wpForcing endogForecast shockForecast at eq
  simp only [Nat.add_zero, hd0, hu0, hlag, hnow] at eq
  exact_mod_cast eq

end
end BLP.Params
