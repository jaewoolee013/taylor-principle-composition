import BLP.ExistFailure
import BLP.Stochastic
/-! The one-inside case cannot absorb a policy surprise at the zero history.
The path is tested against arbitrary date-zero events. -/
namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory
variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℕ → MeasurableSpace Ω} {m : BLP.Params} {Y P R e : Series Ω}

private structure TestValue (μ : Measure Ω) (A : Set Ω) (X : Ω → ℝ) (x : ℝ) : Prop where
  int : Integrable X μ
  val : (∫ ω in A, X ω ∂μ) = x

namespace TestValue
variable {A : Set Ω} {X Z : Ω → ℝ} {x z : ℝ}
private theorem self (A : Set Ω) (h : Integrable X μ) :
    TestValue μ A X (∫ ω in A, X ω ∂μ) := ⟨h,rfl⟩
private theorem add (a : TestValue μ A X x) (b : TestValue μ A Z z) :
    TestValue μ A (fun ω => X ω + Z ω) (x+z) :=
  ⟨a.int.add b.int, by rw [integral_add a.int.integrableOn b.int.integrableOn,a.val,b.val]⟩
private theorem sub (a : TestValue μ A X x) (b : TestValue μ A Z z) :
    TestValue μ A (fun ω => X ω - Z ω) (x-z) :=
  ⟨a.int.sub b.int, by rw [integral_sub a.int.integrableOn b.int.integrableOn,a.val,b.val]⟩
private theorem times (a : TestValue μ A X x) (c : ℝ) :
    TestValue μ A (fun ω => c * X ω) (c*x) :=
  ⟨a.int.const_mul _, by rw [integral_const_mul,a.val]⟩
private theorem over (a : TestValue μ A X x) (c : ℝ) :
    TestValue μ A (fun ω => X ω / c) (x/c) := by
  simp only [div_eq_inv_mul]
  exact a.times _
private theorem transfer (a : TestValue μ A X x) (b : TestValue μ A Z z) (h : X =ᵐ[μ] Z) :
    x = z := a.val.symm.trans ((integral_congr_ae (ae_restrict_of_ae h)).trans b.val)
end TestValue

variable [IsProbabilityMeasure μ]
set_option maxHeartbeats 1800000
theorem surprise_obstruction (hc : m.Clear) (hi : m.inside = 1)
    (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hs : m.RealEquilibrium μ G Y P R 0 0 e) (hb : FirstMoments μ Y P R)
    (he : ARMean μ G e 0) (hY : Y 0 =ᵐ[μ] 0) (hP : P 0 =ᵐ[μ] 0) (hR : R 0 =ᵐ[μ] 0) :
    e 0 =ᵐ[μ] 0 := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (hG 0)
    (fun _ _ _ => (he.integrable 0).integrableOn)
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_ (he.known 0)
      aestronglyMeasurable_zero
  intro A ha _
  let V (X : Series Ω) (i : ℕ) := ∫ ω in A, X i ω ∂μ
  have zv {X : Series Ω} (hx : X 0 =ᵐ[μ] 0) : V X 0 = 0 := by
    unfold V
    rw [integral_congr_ae (ae_restrict_of_ae hx)]
    simp
  have hl (i : ℕ) : MeasurableSet[G i] A := hg (Nat.zero_le i) _ ha
  have hz (i : ℕ) : V e (i+1) = 0 := by
    unfold V
    rw [← setIntegral_condExp (hG i) (he.integrable (i+1)) (hl i),
      integral_congr_ae (ae_restrict_of_ae (he.ar i))]
    simp
  let X : ℕ → RealState := fun i => ![V Y i,V P i,V R i+V e i/m.r,V Y (i+1),V P (i+1)]
  have step (i : ℕ) : m.RealStep (X i) (X (i+1)) := by
    have y0 := TestValue.self A (hs.output.integrable i)
    have y1 := TestValue.self A (hs.output.integrable (i+1))
    have p0 := TestValue.self A (hs.inflation.integrable i)
    have p1 := TestValue.self A (hs.inflation.integrable (i+1))
    have r0 := TestValue.self A (hs.rate.integrable i)
    have r1 := TestValue.self A (hs.rate.integrable (i+1))
    have y2 : TestValue μ A (μ[Y (i+2) | G i]) (V Y (i+2)) :=
      ⟨integrable_condExp,setIntegral_condExp (hG i) (hs.output.integrable _) (hl i)⟩
    have p2 : TestValue μ A (μ[P (i+2) | G i]) (V P (i+2)) :=
      ⟨integrable_condExp,setIntegral_condExp (hG i) (hs.inflation.integrable _) (hl i)⟩
    have iseq := (y1.sub (y0.times m.h)).transfer
      ((y2.sub (y1.times m.h)).sub ((r1.sub p2).times (1-m.h)))
      ((hs.law i).mono fun _ s => by simpa using s.1)
    have pceq := (p1.sub (p0.times m.g)).transfer
      (((p2.sub (p1.times m.g)).times m.b).add
        (((y1.times m.v).add ((y1.sub (y0.times m.h)).over (1-m.h))).times m.k))
      ((hs.law i).mono fun _ s => by simpa using s.2.1)
    have treq := r1.transfer
      (((r0.times m.r).add (((p1.times m.p).add (y1.times m.y)).times (1-m.r))).add
        (TestValue.self A (he.integrable i)))
      ((hs.law i).mono fun _ s => s.2.2)
    refine ⟨rfl,rfl,?_,pceq,?_⟩
    · change V Y (i+1)-m.h*V Y i = V Y (i+2)-m.h*V Y (i+1) -
        (1-m.h)*(V R (i+1)+V e (i+1)/m.r-V P (i+2))
      rw [hz,zero_div,add_zero]
      exact iseq
    · change V R (i+1)+V e (i+1)/m.r = m.r*(V R i+V e i/m.r) +
        (1-m.r)*(m.p*V P (i+1)+m.y*V Y (i+1))
      rw [hz,zero_div,add_zero,mul_add,mul_div_cancel₀ _ m.hr.ne']
      exact treq.trans (by unfold V;ring)
  obtain ⟨C,c⟩ := hb
  have bound {Z : Series Ω} (o : Observed μ G Z) (n : ℕ)
      (l : (∫ ω, |Z n ω| ∂μ) ≤ C) : |V Z n| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_trans
      (setIntegral_le_integral (o.integrable n).norm
        (Eventually.of_forall fun _ => norm_nonneg _)) ?_)
    simpa only [Real.norm_eq_abs] using l
  have bx : ∃ D : ℝ, ∀ n i, |X n i| ≤ D := by
    refine ⟨max C |X 0 2|,fun n i => ?_⟩
    fin_cases i
    · exact (bound hs.output n (c n).1).trans (le_max_left _ _)
    · exact (bound hs.inflation n (c n).2.1).trans (le_max_left _ _)
    · cases n with
      | zero => exact le_max_right _ _
      | succ n =>
        change |V R (n+1)+V e (n+1)/m.r| ≤ _
        rw [hz,zero_div,add_zero]
        exact (bound hs.rate _ (c _).2.2).trans (le_max_left _ _)
    · exact (bound hs.output _ (c (n+1)).1).trans (le_max_left _ _)
    · exact (bound hs.inflation _ (c (n+1)).2.1).trans (le_max_left _ _)
  have ex : V e 0 = 0 := by
    by_contra hn
    have ne : X 0 2 ≠ 0 := by
      change V R 0+V e 0/m.r ≠ 0
      rw [zv hR,zero_add]
      exact div_ne_zero hn m.hr.ne'
    exact m.real_policy_lag_failure hc hi _ ne ⟨X,step,zv hY,zv hP,rfl,bx⟩
  simpa using ex
end
end BLP.Params
