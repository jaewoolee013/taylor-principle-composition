import BLP.Forecast

/-!
# A timing correction to (18) of Dallas WP 152

All forecasts below use one information date, including Y 2. If the paper
writes this date as T−1, then Y 2 means E_{T−1} Y_T and Y 3 means E_{T−1} Y_{T+1}.
The proof works also when the two exterior roots coincide.
-/
namespace BLP.Params
noncomputable section

private def BSeq (x : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C

namespace BSeq
variable {x y : ℕ → ℂ}

private theorem shift (h : BSeq x) (k : ℕ) : BSeq (fun n => x (n+k)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, fun _ => hC _⟩

private theorem times (h : BSeq x) (a : ℂ) : BSeq (fun n => a * x n) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨‖a‖ * C, fun n => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

private theorem sub (h : BSeq x) (g : BSeq y) : BSeq (fun n => x n - y n) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  exact ⟨C+D, fun n => (norm_sub_le _ _).trans (add_le_add (hC n) (hD n))⟩

private theorem add (h : BSeq x) (g : BSeq y) : BSeq (fun n => x n + y n) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  exact ⟨C+D, fun n => (norm_add_le _ _).trans (add_le_add (hC n) (hD n))⟩

private theorem ar {a : ℂ} (ha : ‖a‖ ≤ 1) (h : ∀ i, x (i+1) = a*x i) : BSeq x := by
  refine ⟨‖x 0‖, fun n => ?_⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [h, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ih

private theorem kill (h : BSeq x) {a : ℂ} (ha : 1 < ‖a‖)
    (e : ∀ i, x (i+1) = a*x i) : ∀ n, x n = 0 := by
  obtain ⟨C,hC⟩ := h
  intro n
  have ht (k : ℕ) : x (n+k) = a^k*x n := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, e, ih, pow_succ', mul_assoc]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/‖x n‖) ha
  have he := hC (n+k)
  rw [ht, norm_mul, norm_pow] at he
  exact (not_lt_of_ge he) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hk)

private theorem kill_two (h : BSeq x) {a b : ℂ} (ha : 1 < ‖a‖) (hb : 1 < ‖b‖)
    (e : ∀ n, x (n+2) - (a+b)*x (n+1) + a*b*x n = 0) : x 0 = 0 := by
  have hv := (h.shift 1).sub (h.times a)
  have he : ∀ n, x (n+1) - a*x n = 0 := by
    apply hv.kill hb
    intro n
    linear_combination e n
  exact h.kill ha (fun n => sub_eq_zero.mp (he n)) 0

end BSeq

/-- The stable cubic and the two exterior factors, with multiplicities. -/
def Factored18 (m : BLP.Params) (s t v a b : ℂ) : Prop :=
  ∀ z : ℂ, m.wpQuintic z = (z^3-s*z^2+t*z-v)*(z-a)*(z-b)

theorem factored18_of_roots (m : BLP.Params) (l j k a b : ℂ)
    (h : ∀ z : ℂ, m.wpQuintic z = (z-l)*(z-j)*(z-k)*(z-a)*(z-b)) :
    m.Factored18 (l+j+k) (l*j+l*k+j*k) (l*j*k) a b := by
  intro z
  rw [h]
  ring

variable {m : BLP.Params} {s t v a b : ℂ} {Y P R d u e : ℕ → ℂ}

set_option maxHeartbeats 1500000 in
private theorem factors (hf : m.Factored18 s t v a b) :
    (m.wpA4 : ℂ) = -s-a-b ∧ (m.wpA3 : ℂ) = t+(a+b)*s+a*b ∧
    (m.wpA2 : ℂ) = -v-(a+b)*t-a*b*s ∧ (m.wpA1 : ℂ) = (a+b)*v+a*b*t ∧
    (m.wpA0 : ℂ) = -a*b*v := by
  have h0 := hf 0
  have h1 := hf 1
  have hm := hf (-1)
  have h2 := hf 2
  have hn := hf (-2)
  unfold wpQuintic at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (h2+hn-4*h1-4*hm+6*h0)/24
  · linear_combination (h2-hn-2*h1+2*hm)/12
  · linear_combination (16*h1+16*hm-h2-hn-30*h0)/24
  · linear_combination (8*h1-8*hm-h2+hn)/12
  · linear_combination h0

private def block (s t v : ℂ) (Y : ℕ → ℂ) (n : ℕ) : ℂ :=
  Y (n+3) - s*Y (n+2) + t*Y (n+1) - v*Y n

private lemma forecast_shift (hx : m.FixedForecast Y P R d u e) (n : ℕ) :
    m.FixedForecast (fun i => Y (n+i)) (fun i => P (n+i)) (fun i => R (n+i))
      (fun i => d (n+i)) (fun i => u (n+i)) (fun i => e (n+i)) :=
  fun i => hx (n+i)

private lemma block_eq (hx : m.FixedForecast Y P R d u e)
    (hf : m.Factored18 s t v a b) {rd ru : ℂ}
    (hd : ∀ i, d (i+1) = rd*d i) (hu : ∀ i, u (i+1) = ru*u i) (he : ∀ i, e (i+1) = 0)
    (n : ℕ) :
    block s t v Y (n+2) - (a+b)*block s t v Y (n+1) + a*b*block s t v Y n =
      m.wpForcing rd ru (d n) (u n) := by
  have hr := (forecast_shift hx n).equation4 rd ru (fun i => hd (n+i))
    (fun i => hu (n+i)) (fun i => he (n+i))
  obtain ⟨h4,h3,h2,h1,h0⟩ := factors hf
  unfold wpOutput at hr
  rw [h4,h3,h2,h1,h0,Nat.add_zero] at hr
  unfold block
  linear_combination hr

private lemma particular {r : ℂ} (ha : 1 < ‖a‖) (hb : 1 < ‖b‖) (hr : ‖r‖ ≤ 1)
    (hd : ∀ i, d (i+1) = r*d i) (c : ℂ) (n : ℕ) :
    let k := c/((a-r)*(b-r))
    k*d (n+2) - (a+b)*(k*d (n+1)) + a*b*(k*d n) = c*d n := by
  have h₁ : a-r ≠ 0 := sub_ne_zero.mpr (fun h => not_lt_of_ge hr (h ▸ ha))
  have h₂ : b-r ≠ 0 := sub_ne_zero.mpr (fun h => not_lt_of_ge hr (h ▸ hb))
  dsimp only
  rw [hd (n+1),hd n]
  field_simp
  ring

/-- Corrected (18). The three inputs Y 0, Y 1, Y 2 are forecast coordinates
at a common information date, and Y 2 is a one-step-ahead forecast. -/
theorem FixedForecast.equation18 (hx : m.FixedForecast Y P R d u e)
    (hf : m.Factored18 s t v a b) (ha : 1 < ‖a‖) (hb : 1 < ‖b‖)
    {rd ru : ℂ} (hrd : ‖rd‖ ≤ 1) (hru : ‖ru‖ ≤ 1)
    (hd : ∀ i, d (i+1) = rd*d i) (hu : ∀ i, u (i+1) = ru*u i) (he : ∀ i, e (i+1) = 0)
    (hy : ∃ C : ℝ, ∀ i, ‖Y i‖ ≤ C) :
    Y 3 = s*Y 2 - t*Y 1 + v*Y 0 +
      ((rd-m.r)*(rd-m.g)*(1-m.b*rd))/(m.b*(a-rd)*(b-rd))*d 0 -
      (((1-m.r)*m.p+m.r-ru)*(1-m.h)*ru^2)/(m.b*(a-ru)*(b-ru))*u 0 := by
  let cd : ℂ := (m.b : ℂ)⁻¹*(rd-m.r)*(rd-m.g)*(1-m.b*rd)
  let cu : ℂ := (m.b : ℂ)⁻¹*((1-m.r)*m.p+m.r-ru)*(1-m.h)*ru^2
  let kd := cd/((a-rd)*(b-rd))
  let ku := cu/((a-ru)*(b-ru))
  let residual := fun n => block s t v Y n - kd*d n + ku*u n
  change BSeq Y at hy
  have hr : BSeq residual :=
    (((((hy.shift 3).sub ((hy.shift 2).times s)).add ((hy.shift 1).times t)).sub
      (hy.times v)).sub ((BSeq.ar hrd hd).times kd)).add ((BSeq.ar hru hu).times ku)
  have h0 : residual 0 = 0 := by
    apply hr.kill_two ha hb
    intro n
    have h1 := block_eq hx hf hd hu he n
    have h2 := particular ha hb hrd hd cd n
    have h3 := particular ha hb hru hu cu n
    change _ = cd*d n - cu*u n at h1
    change kd*d (n+2) - (a+b)*(kd*d (n+1)) + a*b*(kd*d n) = cd*d n at h2
    change ku*u (n+2) - (a+b)*(ku*u (n+1)) + a*b*(ku*u n) = cu*u n at h3
    unfold residual
    linear_combination h1 - h2 + h3
  have hk : kd = ((rd-m.r)*(rd-m.g)*(1-m.b*rd))/(m.b*(a-rd)*(b-rd)) := by
    unfold kd cd
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hk' : ku = (((1-m.r)*m.p+m.r-ru)*(1-m.h)*ru^2)/(m.b*(a-ru)*(b-ru)) := by
    unfold ku cu
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [← hk, ← hk']
  unfold residual block at h0
  norm_num at h0
  linear_combination h0

end
end BLP.Params
