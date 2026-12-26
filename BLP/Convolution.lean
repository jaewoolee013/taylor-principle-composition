import BLP.ImpulseDefs

/-!
# From an impulse response to a stochastic solution

An input X with one-step conditional mean a X is written as a sum of current
and earlier innovations. At the initial date the innovation is X itself.
Convolution uses a finite sum at each date. The term with the next
innovation vanishes only after conditioning. A geometric bound on the
deterministic impulse response then gives uniformly bounded first moments.
-/

namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℕ → MeasurableSpace Ω} {X : Series Ω} {a : ℝ}

private def news (a : ℝ) (X : Series Ω) : Series Ω
  | 0 => X 0
  | t+1 => fun ω => X (t+1) ω - a*X t ω

private def mix (ξ : Series Ω) (f : ℕ → ℝ) : Series Ω :=
  fun t ω => ∑ j ∈ Finset.range (t+1), f (t-j) * ξ j ω

private def nextCoeff (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n+1)

omit M in
private theorem mix_next (ξ : Series Ω) (f : ℕ → ℝ) (t : ℕ) :
    mix ξ f (t+1) = mix ξ (nextCoeff f) t + f 0 • ξ (t+1) := by
  funext ω
  simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nextCoeff]
  rw [Finset.sum_range_succ _ (t+1), Nat.sub_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

omit M in
private theorem mix_after (ξ : Series Ω) {f : ℕ → ℝ} (hf : f 0 = 0) (t : ℕ) :
    mix ξ f (t+1) = mix ξ (nextCoeff f) t := by
  rw [mix_next, hf, zero_smul, add_zero]

omit M in
private theorem mix_power (a : ℝ) (X : Series Ω) (t : ℕ) (ω : Ω) :
    mix (news a X) (fun n => a^n) t ω = X t ω := by
  induction t with
  | zero => simp [mix,news]
  | succ t ih =>
    have he : mix (news a X) (nextCoeff (fun n => a^n)) t ω =
        a * mix (news a X) (fun n => a^n) t ω := by
      simp only [mix,nextCoeff,pow_succ',mul_assoc,Finset.mul_sum]
    rw [mix_next,Pi.add_apply,he,ih,Pi.smul_apply,smul_eq_mul,news,pow_zero]
    ring

private theorem news_integrable (hx : ARMean μ G X a) (t : ℕ) :
    Integrable (news a X t) μ := by
  cases t with
  | zero => exact hx.integrable 0
  | succ t => exact (hx.integrable (t+1)).sub ((hx.integrable t).const_mul a)

private theorem news_known (hx : ARMean μ G X a) (hg : Monotone G) (t : ℕ) :
    AEStronglyMeasurable[G t] (news a X t) μ := by
  cases t with
  | zero => exact hx.known 0
  | succ t =>
    exact (hx.known (t+1)).sub
      (AEStronglyMeasurable.mono (hg (Nat.le_succ t)) ((hx.known t).const_smul a))

private theorem mix_integrable (hx : ARMean μ G X a) (f : ℕ → ℝ) (t : ℕ) :
    Integrable (mix (news a X) f t) μ :=
  integrable_finsetSum _ (fun j _ => (news_integrable hx j).const_mul (f (t-j)))

private theorem mix_known (hx : ARMean μ G X a) (hg : Monotone G) (f : ℕ → ℝ) (t : ℕ) :
    AEStronglyMeasurable[G t] (mix (news a X) f t) μ := by
  induction t generalizing f with
  | zero =>
    rw [show mix (news a X) f 0 = f 0 • X 0 by ext; simp [mix, news]]
    exact (hx.known _).const_smul _
  | succ t ih =>
    rw [mix_next]
    exact (AEStronglyMeasurable.mono (hg (Nat.le_succ t)) (ih _)).add
      ((news_known hx hg (t+1)).const_smul _)

private theorem mix_observed (hx : ARMean μ G X a) (hg : Monotone G)
    {f : ℕ → ℝ} (hf : f 0 = 0) : Observed μ G (mix (news a X) f) where
  integrable := mix_integrable hx f
  lag := mix_known hx hg f
  now t := by
    rw [mix_after _ hf]
    exact mix_known hx hg _ _

private theorem news_moment (hx : ARMean μ G X a) (ha : |a| < 1)
    (hm : momentOne μ X) : momentOne μ (news a X) := by
  obtain ⟨C,hC⟩ := hm
  have hc : 0 ≤ C := (integral_nonneg (fun _ => abs_nonneg _)).trans (hC 0)
  refine ⟨C+C, fun t => ?_⟩
  cases t with
  | zero => exact (hC 0).trans (le_add_of_nonneg_right hc)
  | succ t =>
    have h₁ := (hx.integrable (t+1)).abs
    have h₂ := (hx.integrable t).abs.const_mul |a|
    calc
      _ ≤ ∫ ω, |X (t+1) ω| + |a| *|X t ω| ∂μ := by
        apply integral_mono (news_integrable hx (t+1)).abs (h₁.add h₂)
        intro ω
        change |X (t+1) ω - a*X t ω| ≤ |X (t+1) ω| + |a| *|X t ω|
        rw [← abs_mul]
        exact abs_sub _ _
      _ ≤ C+C := by
        rw [integral_add h₁ h₂, integral_const_mul]
        exact add_le_add (hC _) ((mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)).trans
          (mul_le_of_le_one_left hc ha.le))

variable [IsProbabilityMeasure μ]

private theorem news_unpredictable (hx : ARMean μ G X a) (hG : ∀ t, G t ≤ M) (t : ℕ) :
    μ[news a X (t+1) | G t] =ᵐ[μ] 0 := by
  refine (condExp_sub (hx.integrable (t+1)) ((hx.integrable t).const_mul a) (G t)).trans ?_
  have h0 := condExp_of_aestronglyMeasurable' (hG t)
    ((hx.known t).const_smul a) ((hx.integrable t).const_mul a)
  filter_upwards [hx.ar t,h0] with ω har hk
  change μ[X (t+1) | G t] ω - μ[a • X t | G t] ω = 0
  rw [har,hk,Pi.smul_apply,smul_eq_mul,sub_self]

private theorem mixed_expectation (hx : ARMean μ G X a) (hg : Monotone G)
    (hG : ∀ t, G t ≤ M) (f : ℕ → ℝ) (t : ℕ) :
    μ[mix (news a X) f (t+1) | G t] =ᵐ[μ] mix (news a X) (nextCoeff f) t := by
  rw [mix_next]
  refine (condExp_add (mix_integrable hx (nextCoeff f) t)
    ((news_integrable hx (t+1)).const_mul (f 0)) (G t)).trans ?_
  have h1 := condExp_of_aestronglyMeasurable' (hG t)
    (mix_known hx hg (nextCoeff f) t) (mix_integrable hx _ _)
  have h2 := condExp_smul (μ := μ) (f 0) (news a X (t+1)) (G t)
  filter_upwards [h1,h2,news_unpredictable hx hG t] with ω hm he hn
  change μ[mix (news a X) (nextCoeff f) t | G t] ω +
    μ[(f 0) • news a X (t+1) | G t] ω = _
  rw [hm,he,Pi.smul_apply,hn,Pi.zero_apply,smul_zero,add_zero]

omit [IsProbabilityMeasure μ] in
private theorem mix_moments (hx : ARMean μ G X a) (f : ℕ → ℝ) {C r B : ℝ}
    (hc : 0 ≤ C) (hr : 0 < r) (hr' : r < 1) (hf : ∀ i, |f i| ≤ C*r^i)
    (hb : ∀ i, (∫ ω, |news a X i ω| ∂μ) ≤ B) (t : ℕ) :
    (∫ ω, |mix (news a X) f t ω| ∂μ) ≤ C*B/(1-r) := by
  have hb' : 0 ≤ B := (integral_nonneg (fun _ => abs_nonneg _)).trans (hb 0)
  let term := fun j ω => |f (t-j)| * |news a X j ω|
  have hi (j : ℕ) (_ : j ∈ Finset.range (t+1)) : Integrable (term j) μ :=
    (news_integrable hx j).abs.const_mul _
  calc
    _ ≤ ∫ ω, ∑ j ∈ Finset.range (t+1), term j ω ∂μ := by
      apply integral_mono (mix_integrable hx f t).abs (integrable_finsetSum _ hi)
      intro ω
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ =>
        (abs_mul _ _).le))
    _ = ∑ j ∈ Finset.range (t+1), |f (t-j)| * (∫ ω, |news a X j ω| ∂μ) := by
      rw [integral_finsetSum _ hi]
      simp only [term, integral_const_mul]
    _ ≤ ∑ j ∈ Finset.range (t+1), C*B*r^(t-j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hi' : 0 ≤ (∫ ω, |news a X j ω| ∂μ) := integral_nonneg (fun _ => abs_nonneg _)
      exact (mul_le_mul (hf (t-j)) (hb j) hi' (by positivity)).trans (by exact le_of_eq (by ring))
    _ = C*B * ∑ j ∈ Finset.range (t+1), r^j := by
      rw [← Finset.mul_sum]
      exact congrArg (C*B*·) (Finset.sum_range_reflect (fun j => r^j) (t+1))
    _ ≤ C*B/(1-r) := by
      rw [le_div_iff₀ (sub_pos.mpr hr'),mul_assoc,geom_sum_mul_neg]
      exact mul_le_of_le_one_right (mul_nonneg hc hb') (sub_le_self _ (pow_nonneg hr.le _))

omit M [IsProbabilityMeasure μ] in
private theorem mix_add (ξ : Series Ω) (f g : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    mix ξ (fun i => f i + g i) t ω = mix ξ f t ω + mix ξ g t ω := by
  simp only [mix, add_mul, Finset.sum_add_distrib]

omit M [IsProbabilityMeasure μ] in
private theorem mix_sub (ξ : Series Ω) (f g : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    mix ξ (fun i => f i - g i) t ω = mix ξ f t ω - mix ξ g t ω := by
  simp only [mix, sub_mul, Finset.sum_sub_distrib]

omit M [IsProbabilityMeasure μ] in
private theorem mix_scale (ξ : Series Ω) (c : ℝ) (f : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    mix ξ (fun i => c * f i) t ω = c * mix ξ f t ω := by
  simp only [mix, mul_assoc, Finset.mul_sum]

omit M [IsProbabilityMeasure μ] in
private theorem mix_div (ξ : Series Ω) (c : ℝ) (f : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    mix ξ (fun i => f i / c) t ω = mix ξ f t ω / c := by
  simp only [div_eq_inv_mul,mix_scale]

variable {m : Params} {d u e : ℝ} {x : ℕ → RealState}

private theorem mix_law (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (hx : ARMean μ G X a) (hi : m.Impulse a d u e 0 x) :
    m.RealEquilibrium μ G
      (mix (news a X) (fun i => x i 0)) (mix (news a X) (fun i => x i 1))
      (mix (news a X) (fun i => x i 2))
      (timesSeries d X) (timesSeries u X) (timesSeries e X) := by
  have h0 : x 0 0 = 0 := hi.initial 0
  have h1 : x 0 1 = 0 := hi.initial 1
  have h2 : x 0 2 = 0 := hi.initial 2
  have h03 (t : ℕ) : mix (news a X) (fun i => x i 0) (t+1) =
      mix (news a X) (fun i => x i 3) t := by
    rw [mix_after _ h0]
    have he : nextCoeff (fun i => x i 0) = (fun i => x i 3) :=
      funext (fun i => (hi.step i).1)
    rw [he]
  have h14 (t : ℕ) : mix (news a X) (fun i => x i 1) (t+1) =
      mix (news a X) (fun i => x i 4) t := by
    rw [mix_after _ h1]
    have he : nextCoeff (fun i => x i 1) = (fun i => x i 4) :=
      funext (fun i => (hi.step i).2.1)
    rw [he]
  refine ⟨mix_observed hx hg h0,mix_observed hx hg h1,mix_observed hx hg h2,?_⟩
  intro t
  rw [h03 (t+1),h14 (t+1),h03 t,h14 t,mix_after _ (f := fun i => x i 2) h2 t]
  filter_upwards [mixed_expectation hx hg hG (fun i => x i 3) t,
    mixed_expectation hx hg hG (fun i => x i 4) t] with ω hy hp
  rw [hy,hp]
  have his := congrArg (fun f => mix (news a X) f t ω)
    (funext fun i => (hi.step i).2.2.1)
  have hpc := congrArg (fun f => mix (news a X) f t ω)
    (funext fun i => (hi.step i).2.2.2.1)
  have htr := congrArg (fun f => mix (news a X) f t ω)
    (funext fun i => (hi.step i).2.2.2.2)
  simp only [mix_add,mix_sub,mix_div,mix_scale,mix_power] at his hpc htr
  exact ⟨his,hpc,htr⟩

/-- Superposition of the deterministic response to a unit AR impulse against
the realised innovations. The initial lag is zero pointwise. No assumption
of independence or identical distribution of the innovations is needed. -/
theorem convolve (hg : Monotone G) (hG : ∀ t, G t ≤ M) (ha : |a| < 1)
    (hx : ARMean μ G X a) (hm : momentOne μ X) (hi : m.Impulse a d u e 0 x) :
    ∃ Y P R : Series Ω,
      m.RealEquilibrium μ G Y P R (timesSeries d X) (timesSeries u X) (timesSeries e X) ∧
      FirstMoments μ Y P R ∧ (∀ ω, Y 0 ω = 0 ∧ P 0 ω = 0 ∧ R 0 ω = 0) := by
  refine ⟨_,_,_,mix_law hg hG hx hi,?_,?_⟩
  · obtain ⟨C,r,hc,hr,hr',hf⟩ := hi.decay
    obtain ⟨B,hb⟩ := news_moment hx ha hm
    have bound (i : Fin 5) :=
      mix_moments hx (fun j => x j i) hc hr hr' (fun n => hf n i) hb
    exact ⟨C*B/(1-r), fun t => ⟨bound 0 t,bound 1 t,bound 2 t⟩⟩
  · intro ω
    have h0 : x 0 0 = 0 := hi.initial 0
    have h1 : x 0 1 = 0 := hi.initial 1
    have h2 : x 0 2 = 0 := hi.initial 2
    simp [mix,h0,h1,h2]

end
end BLP.Params
