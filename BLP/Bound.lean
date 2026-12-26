import BLP.Model

/-!
# Bounded geometric modes and the passage from forecasts to realised paths

A state forecast has two indices: its information date t and a nonnegative
horizon n. No restriction is placed on how a one-step-ahead forecast of the
next two jump variables relates to their later observations. Only the known
lag entries are carried forward without forecast errors at the next date.
-/

namespace BLP.Params
open Matrix

/-- A bounded sequence has zero projection on any expanding left mode. -/
theorem vanishes {x : ℕ → State} (hx : ∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C)
    (w : State) (z : ℂ) (hz : 1 < ‖z‖)
    (h : ∀ n, w ⬝ᵥ x (n+1) = z * (w ⬝ᵥ x n)) : ∀ n, w ⬝ᵥ x n = 0 := by
  obtain ⟨C, hC⟩ := hx
  have hb (n : ℕ) : ‖w ⬝ᵥ x n‖ ≤ ∑ i, ‖w i‖ * C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n i) (norm_nonneg _)
  intro n
  have ht (k : ℕ) : w ⬝ᵥ x (n+k) = z^k * (w ⬝ᵥ x n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, h, ih, pow_succ', mul_assoc]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    ((∑ i, ‖w i‖ * C)/‖w ⬝ᵥ x n‖) hz
  have he := hb (n+k)
  rw [ht, norm_mul, norm_pow] at he
  exact (not_lt_of_ge he) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hk)

/-- At any fixed information date, zero predetermined differences determine
zero current jumps whenever the homogeneous forecast difference is bounded. -/
def JumpUnique (m : BLP.Params) : Prop :=
  ∀ x : ℕ → State, (∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) →
    (∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0) →
    x 0 0 = 0 → x 0 1 = 0 → x 0 2 = 0 → x 0 3 = 0 ∧ x 0 4 = 0

/-- Same known history, in the order (output, inflation, policy rate). -/
def SameLags (s t : State) : Prop := s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2

variable {m : BLP.Params}

/-- Equality of the full fixed-date paths with the same lagged variables and
shock forecasts. The bound is needed only on their difference. -/
theorem JumpUnique.path (hj : m.JumpUnique)
    {x y : ℕ → State} {d u e : ℕ → ℂ}
    (hx : ∀ n, m.ModelStep (x n) (x (n+1)) (d n) (u n) (e n))
    (hy : ∀ n, m.ModelStep (y n) (y (n+1)) (d n) (u n) (e n))
    (hb : ∃ C : ℝ, ∀ n i, ‖x n i - y n i‖ ≤ C)
    (hl : SameLags (x 0) (y 0)) : ∀ n, x n = y n := by
  have hh (n : ℕ) : m.ModelStep (x n - y n) (x (n+1) - y (n+1)) 0 0 0 := by
    rw [modelStep_iff, forcing_zero, add_zero]
    exact m.difference_step (hx n) (hy n)
  obtain ⟨h0,h1,h2⟩ := hl
  obtain ⟨h3,h4⟩ := hj (fun n => x n - y n) hb hh
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
  intro n
  induction n with
  | zero =>
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact sub_eq_zero.mp h3
    · exact sub_eq_zero.mp h4
  | succ n ih =>
    rw [(m.modelStep_iff _ _ _ _ _).mp (hx n), (m.modelStep_iff _ _ _ _ _).mp (hy n), ih]

/-- Laws for a table of forecasts along one realisation. The n=0 jump variables
are observations. Bounds may depend on t and on the realisation. -/
structure ForecastTable (m : BLP.Params) (x : ℕ → ℕ → State)
    (d u e : ℕ → ℕ → ℂ) : Prop where
  step : ∀ t n, m.ModelStep (x t n) (x t (n+1)) (d t n) (u t n) (e t n)
  roll : ∀ t, SameLags (x (t+1) 0) (x t 1)
  bounded : ∀ t, ∃ C : ℝ, ∀ n i, ‖x t n i‖ ≤ C

/-- Induction over information dates. This conclusion is pointwise and applies
also when the two sets of conditional forecasts were formed using different
beliefs about future endogenous variables. -/
theorem JumpUnique.tables (hj : m.JumpUnique)
    {x y : ℕ → ℕ → State} {d u e : ℕ → ℕ → ℂ}
    (hx : ForecastTable m x d u e) (hy : ForecastTable m y d u e)
    (hl : SameLags (x 0 0) (y 0 0)) : ∀ t n, x t n = y t n := by
  have hb (t : ℕ) : ∃ C : ℝ, ∀ n i, ‖x t n i - y t n i‖ ≤ C := by
    obtain ⟨X,hX⟩ := hx.bounded t
    obtain ⟨Y,hY⟩ := hy.bounded t
    exact ⟨X+Y, fun n i => (norm_sub_le _ _).trans (add_le_add (hX n i) (hY n i))⟩
  intro t
  induction t with
  | zero => exact hj.path (hx.step 0) (hy.step 0) (hb 0) hl
  | succ t ih =>
    apply hj.path (hx.step (t+1)) (hy.step (t+1)) (hb (t+1))
    have he := hx.roll t
    rw [ih 1] at he
    obtain ⟨a,b,c⟩ := he
    obtain ⟨d',u',e'⟩ := hy.roll t
    exact ⟨a.trans d'.symm, b.trans u'.symm, c.trans e'.symm⟩

end BLP.Params
