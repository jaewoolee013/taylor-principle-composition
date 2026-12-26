import BLP.Stochastic
import BLP.Correction
import BLP.Results

/-!
# A counterexample to the printed timing of (18)

Let ξ be a bounded adapted input with strictly unpredictable next innovation
(conditional mean zero, and ξ₁ is not a.s. zero). This includes fair independent
signs with their natural filtration. Demand and policy innovations in this
example use the same ξ contemporaneously. No assumption of cross-series
independence is made.
-/

namespace BLP.Params.Timing
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

def spec : BLP.Params where
  h := 4/5
  g := 4/7
  r := 1/3
  b := 1/2
  k := 1/28
  v := 2
  p := 5/2
  y := 0
  hh := by norm_num
  hH := by norm_num
  hg := by norm_num
  hG := by norm_num
  hr := by norm_num
  hR := by norm_num
  hb := by norm_num
  hB := by norm_num
  hk := by norm_num
  hv := by norm_num
  hp := by norm_num
  hy := by norm_num

theorem active : spec.GTP := by norm_num [GTP, spec]

theorem strict : spec.Strict := spec.product_strict active (by norm_num [prodLag,spec])

theorem five_roots (z : ℂ) :
    spec.wpQuintic z = (z-2/5)*(z-1/2)*(z-4/7)*(z-4/3)*(z-2) := by
  rw [wpQuintic_eq]
  norm_num [F, spec, A, B, D]
  ring

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℕ → MeasurableSpace Ω} {ξ : Series Ω}

/-- A bounded innovation, with the only nondegeneracy requirement at date 1. -/
structure Surprises (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (ξ : Series Ω) : Prop where
  adapted : ∀ t, AEStronglyMeasurable[G t] (ξ t) μ
  integrable : ∀ t, Integrable (ξ t) μ
  mean : ∀ t, μ[ξ (t+1) | G t] =ᵐ[μ] 0
  bounded : ∀ t, ∀ᵐ ω ∂μ, |ξ t ω| ≤ 1
  news : ¬ ξ 1 =ᵐ[μ] 0

/-- Output and the nominal rate have the same realised path. -/
def out (ξ : Series Ω) : Series Ω :=
  Nat.rec (motive := fun _ => Ω → ℝ) 0 (fun n prev ω => (4/7)*prev ω + ξ n ω)

omit M in
theorem out_succ (ξ : Series Ω) (n : ℕ) :
    out ξ (n+1) = fun ω => (4/7)*out ξ n ω + ξ n ω := rfl

def prices (ξ : Series Ω) : Series Ω := fun t ω => (1/4)*out ξ t ω
def demand (ξ : Series Ω) : Series Ω := fun t ω => (7/5)*ξ t ω
def policy (ξ : Series Ω) : Series Ω := fun t ω => (7/12)*ξ t ω

namespace Surprises

theorem observed (h : Surprises μ G ξ) (hg : Monotone G) : Observed μ G (out ξ) := by
  have ha (t : ℕ) : AEStronglyMeasurable[G t] (out ξ t) μ := by
    induction t with
    | zero => exact stronglyMeasurable_const.aestronglyMeasurable
    | succ t ih =>
      exact AEStronglyMeasurable.mono (hg (Nat.le_succ t))
        ((ih.const_smul (4/7 : ℝ)).add (h.adapted t))
  refine ⟨?_, ha, fun t => ((ha t).const_smul (4/7 : ℝ)).add (h.adapted t)⟩
  intro i
  induction i with
  | zero => exact integrable_zero _ _ _
  | succ i ih => exact (ih.const_mul _).add (h.integrable i)

theorem state_bound (h : Surprises μ G ξ) (t : ℕ) : ∀ᵐ ω ∂μ, |out ξ t ω| ≤ 7/3 := by
  induction t with
  | zero => exact Eventually.of_forall (fun _ => by norm_num [out])
  | succ t ih =>
    filter_upwards [ih,h.bounded t] with ω hi hb
    rw [out_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/7)]
    linarith

private theorem scaled_mean (h : Surprises μ G ξ) (a : ℝ) (t : ℕ) :
    μ[fun ω => a*ξ (t+1) ω | G t] =ᵐ[μ] 0 := by
  refine (condExp_smul a (ξ (t+1)) (G t)).trans ?_
  filter_upwards [h.mean t] with ω hw
  simp [hw]

theorem demand_ar (h : Surprises μ G ξ) : ARMean μ G (demand ξ) 0 where
  integrable t := (h.integrable t).const_mul _
  known t := (h.adapted t).const_smul (7/5 : ℝ)
  ar t := by
    simp only [zero_mul]
    exact h.scaled_mean (7/5) t

theorem policy_mean (h : Surprises μ G ξ) (t : ℕ) :
    μ[policy ξ (t+1) | G t] =ᵐ[μ] 0 := h.scaled_mean _ _

variable [IsProbabilityMeasure μ]

theorem forecast (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    μ[out ξ (t+2) | G t] =ᵐ[μ] fun ω => (4/7)*out ξ (t+1) ω := by
  have hy := h.observed hg
  have hk := condExp_of_aestronglyMeasurable' (hG t) (hy.now t) (hy.integrable (t+1))
  refine (condExp_add ((hy.integrable (t+1)).const_mul (4/7)) (h.integrable (t+1)) (G t)).trans ?_
  filter_upwards [condExp_smul (μ := μ) (4/7 : ℝ) (out ξ (t+1)) (G t),
    hk, h.mean t] with ω hs hc hm
  change μ[(4/7 : ℝ) • out ξ (t+1) | G t] ω + μ[ξ (t+1) | G t] ω = _
  rw [hs,hm, Pi.smul_apply,hc,Pi.zero_apply,add_zero]
  rfl

theorem model (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) :
    spec.RealEquilibrium μ G (out ξ) (prices ξ) (out ξ) (demand ξ) 0 (policy ξ) := by
  have hy := h.observed hg
  have hp : Observed μ G (prices ξ) :=
    ⟨fun i => (hy.integrable i).const_mul _, fun i => (hy.lag i).const_smul (1/4 : ℝ),
      fun i => (hy.now i).const_smul (1/4 : ℝ)⟩
  refine ⟨hy,hp,hy,?_⟩
  intro t
  have hm : μ[prices ξ (t+2) | G t] =ᵐ[μ] fun ω => (1/4)*μ[out ξ (t+2) | G t] ω :=
    condExp_smul (μ := μ) (1/4 : ℝ) (out ξ (t+2)) (G t)
  filter_upwards [h.forecast hg hG t, hm] with ω h₁ h₂
  rw [h₂,h₁]
  simp only [spec,prices,demand,policy,out_succ,Pi.zero_apply]
  exact ⟨by ring,by ring,by ring⟩

theorem moments (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) :
    FirstMoments μ (out ξ) (prices ξ) (out ξ) := by
  refine ⟨7/3, fun i => ?_⟩
  have hs := h.model hg hG
  have he : (∫ ω, (7:ℝ)/3 ∂μ) = 7/3 := by simp
  have hu : (∫ ω, |out ξ i ω| ∂μ) ≤ 7/3 := by
    exact (integral_mono_ae (hs.output.integrable i).abs (integrable_const (7/3))
      (h.state_bound i)).trans he.le
  refine ⟨hu,?_,hu⟩
  apply le_trans _ hu
  apply integral_mono (hs.inflation.integrable i).abs (hs.output.integrable i).abs
  intro ω
  change |(1/4 : ℝ)*out ξ i ω| ≤ |out ξ i ω|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)

theorem ahead_two (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    μ[out ξ (t+3) | G t] =ᵐ[μ] fun ω => (4/7)^2*out ξ (t+1) ω := by
  have ht := condExp_condExp_of_le (μ := μ) (f := out ξ (t+3)) (hg (Nat.le_succ t)) (hG (t+1))
  have hc := condExp_congr_ae (m := G t) (h.forecast hg hG (t+1))
  have hm := condExp_smul (μ := μ) (4/7 : ℝ) (out ξ (t+2)) (G t)
  filter_upwards [ht.symm.trans (hc.trans hm), h.forecast hg hG t] with ω he hw
  rw [he, Pi.smul_apply, hw, smul_eq_mul]
  ring

end Surprises

/-- Right side of (18), with the displayed five roots and ρd = ρu = 0.
The markup term vanishes. The first slot distinguishes forecast from observation. -/
def rhs18 (future current lagged shock : ℝ) : ℝ :=
  (2/5 + 1/2 + 4/7)*future -
    (2/5*(1/2) + 2/5*(4/7) + 1/2*(4/7))*current +
    (2/5*(1/2)*(4/7))*lagged +
    ((0-spec.r)*(0-spec.g)*(1-spec.b*0))/(spec.b*(4/3-0)*(2-0))*shock

variable [IsProbabilityMeasure μ]

theorem corrected (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    ∀ᵐ ω ∂μ, μ[out ξ (t+3) | G t] ω =
      rhs18 (μ[out ξ (t+2) | G t] ω) (out ξ (t+1) ω) (out ξ t ω) (demand ξ t ω) := by
  filter_upwards [h.ahead_two hg hG t, h.forecast hg hG t] with ω h₁ h₂
  rw [h₁,h₂]
  unfold rhs18 demand
  simp only [spec,out_succ]
  ring

theorem discrepancy (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    ∀ᵐ ω ∂μ, rhs18 (out ξ (t+2) ω) (out ξ (t+1) ω) (out ξ t ω) (demand ξ t ω) -
      μ[out ξ (t+3) | G t] ω = (103/70)*ξ (t+1) ω := by
  filter_upwards [corrected h hg hG t, h.forecast hg hG t] with ω h₁ h₂
  rw [h₁,h₂, show out ξ (t+2) ω = (4/7)*out ξ (t+1) ω + ξ (t+1) ω by rfl]
  unfold rhs18
  ring

theorem printed_fails (h : Surprises μ G ξ) (hg : Monotone G) (hG : ∀ t, G t ≤ M) :
    ¬ ∀ᵐ ω ∂μ, μ[out ξ 3 | G 0] ω =
      rhs18 (out ξ 2 ω) (out ξ 1 ω) (out ξ 0 ω) (demand ξ 0 ω) := by
  intro hp
  apply h.news
  filter_upwards [discrepancy h hg hG 0, hp] with ω ha hb
  change ξ 1 ω = 0
  norm_num at ha
  rw [hb, sub_self] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left (by norm_num)

end
end BLP.Params.Timing
