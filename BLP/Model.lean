import BLP.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Conditional transition and the quintic

Current information date t. Entries of s are (Y₋, π₋, R₋, Y, π).
Entries of t' are (Y, π, R, E Y₊, E π₊). The one-period expectational equations
do not identify actual future output with its forecast. The same linear relations
can be imposed on paths of forecasts taken at a fixed date.
-/
namespace BLP.Params
noncomputable section
open Matrix

abbrev State := Fin 5 → ℂ

variable (m : BLP.Params)

/-- Dallas Fed WP 152, (1)–(3), complexified. The three innovations on the
right are d_t, u_t and ε_{R,t} (the former two are the shock *levels*). -/
def ModelStep (s t : State) (d u e : ℂ) : Prop :=
  t 0 = s 3 ∧ t 1 = s 4 ∧
  s 3 - m.h*s 0 = (t 3 - m.h*s 3) - (1-m.h)*(t 2 - t 4) + d ∧
  s 4 - m.g*s 1 = m.b*(t 4 - m.g*s 4) +
    m.k*(m.v*s 3 + (s 3 - m.h*s 0)/(1-m.h)) + u ∧
  t 2 = m.r*s 2 + (1-m.r)*(m.p*s 4 + m.y*s 3) + e

/-- Solved coefficients for the forward Phillips curve and Taylor rule. -/
def pcYlag : ℂ := (m.k : ℂ)*m.h/((1-m.h)*m.b)
def pcPlag : ℂ := -(m.g : ℂ)/m.b
def pcY : ℂ := -(m.k : ℂ)*m.A/((1-m.h)*m.b)
def pcP : ℂ := 1/(m.b : ℂ)+m.g
def trY : ℂ := (1-(m.r : ℂ))*m.y
def trP : ℂ := (1-(m.r : ℂ))*m.p

/-- The first-order 3-predetermined, 2-forward transition. -/
def transition : Matrix (Fin 5) (Fin 5) ℂ := !![
  0, 0, 0, 1, 0;
  0, 0, 0, 0, 1;
  0, 0, m.r, m.trY, m.trP;
  -m.h - (1-m.h)*m.pcYlag, -(1-m.h)*m.pcPlag, (1-m.h)*m.r,
    1+m.h+(1-m.h)*(m.trY-m.pcY), (1-m.h)*(m.trP-m.pcP);
  m.pcYlag, m.pcPlag, 0, m.pcY, m.pcP]

def forcing (d u e : ℂ) : State := ![0, 0, e, (1-m.h)*(e + u/m.b) - d, -u/m.b]

private lemma nonzero_b : (m.b : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr m.hb.ne'

private lemma nonzero_gap : 1 - (m.h : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr m.hH).ne'

private def policy (s : State) (e : ℂ) : ℂ :=
  m.r*s 2 + (1-m.r)*(m.p*s 4 + m.y*s 3) + e

private def inflation (s : State) (u : ℂ) : ℂ :=
  (s 4 - m.g*s 1 - m.k*(m.v*s 3 + (s 3 - m.h*s 0)/(1-m.h)) - u)/m.b + m.g*s 4

private def output (s : State) (d u e : ℂ) : ℂ :=
  s 3 - m.h*s 0 + m.h*s 3 + (1-m.h)*(m.policy s e - m.inflation s u) - d

private lemma inflation_eq (s : State) (u : ℂ) :
    m.inflation s u =
      m.pcYlag*s 0 + m.pcPlag*s 1 + m.pcY*s 3 + m.pcP*s 4 - u/m.b := by
  unfold inflation pcYlag pcPlag pcY pcP A
  push_cast
  have hb := m.nonzero_b
  have hh := m.nonzero_gap
  field_simp
  ring

private lemma solved_step (s : State) (d u e : ℂ) :
    m.transition *ᵥ s + m.forcing d u e =
      ![s 3, s 4, m.policy s e, m.output s d u e, m.inflation s u] := by
  unfold output
  rw [inflation_eq]
  funext i
  fin_cases i <;>
    simp [transition, forcing, policy, trY, trP, dotProduct, Fin.sum_univ_succ] <;>
    ring

/-- Both directions hold pointwise, with unrestricted additive shocks. -/
theorem modelStep_iff (s t : State) (d u e : ℂ) :
    m.ModelStep s t d u e ↔ t = m.transition *ᵥ s + m.forcing d u e := by
  rw [solved_step]
  constructor
  · rintro ⟨ht₀, ht₁, his, hpc, hr⟩
    have hp : t 4 = m.inflation s u := by
      unfold inflation
      rw [← sub_eq_iff_eq_add, eq_div_iff m.nonzero_b]
      linear_combination -hpc
    have ht : t 3 = m.output s d u e := by
      unfold output
      rw [← hp, show m.policy s e = t 2 from hr.symm]
      linear_combination -his
    funext i
    fin_cases i
    · exact ht₀
    · exact ht₁
    · exact hr
    · exact ht
    · exact hp
  · rintro rfl
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · simp [output]
      ring
    · simp [inflation]
      have hb := m.nonzero_b
      have hh := m.nonzero_gap
      field_simp
      ring

@[simp] theorem forcing_zero : m.forcing 0 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [forcing]

/-- Differences of any two solutions with the same shocks are homogeneous.
This does not require a stationarity assumption or a distributional claim. -/
theorem difference_step {s t s' t' : State} {d u e : ℂ}
    (hs : m.ModelStep s t d u e) (hs' : m.ModelStep s' t' d u e) :
    t - t' = m.transition *ᵥ (s - s') := by
  rw [(m.modelStep_iff _ _ _ _ _).mp hs, (m.modelStep_iff _ _ _ _ _).mp hs',
    add_sub_add_right_eq_sub, Matrix.mulVec_sub]

/-- Adding any homogeneous continuation keeps the same affine shocks. -/
theorem add_step {s t : State} {d u e : ℂ} (hs : m.ModelStep s t d u e)
    (v : State) : m.ModelStep (s+v) (t+m.transition *ᵥ v) d u e := by
  rw [modelStep_iff, (m.modelStep_iff _ _ _ _ _).mp hs, Matrix.mulVec_add, add_right_comm]

set_option maxHeartbeats 2000000 in
private theorem sparse_charpoly (z r q w a b c d e f g h i : ℂ) :
    let M : Matrix (Fin 5) (Fin 5) ℂ := !![
      0, 0, 0, 1, 0;
      0, 0, 0, 0, 1;
      0, 0, r, q, w;
      a, b, c, d, e;
      f, g, 0, h, i]
    M.charpoly.eval z = (z-r)*((z^2-z*d-a)*(z^2-z*i-g) - (z*e+b)*(z*h+f)) -
      z*c*(q*(z^2-z*i-g) + w*(z*h+f)) := by
  dsimp only
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.scalar_apply, Matrix.diagonal_apply]
  simp only [Matrix.det_succ_row_zero (n:=3)]
  norm_num [Fin.sum_univ_succ, Matrix.diagonal_apply, Fin.succAbove, Matrix.det_fin_three]
  ring

set_option maxHeartbeats 1500000 in
/-- The determinant identity holds for *all* z. In particular, no division by
z, z−ρ, z−γ or βz−1 occurs. -/
theorem transition_charpoly (z : ℂ) :
    m.transition.charpoly.eval z = m.F z / m.b := by
  unfold transition
  rw [sparse_charpoly]
  unfold pcYlag pcPlag pcY pcP trY trP F D B
  push_cast
  have hb := m.nonzero_b
  have hh := m.nonzero_gap
  field_simp
  ring

/-- Spectral modes are exactly the zeros of the paper's quintic. -/
theorem mode_iff (z : ℂ) :
    (∃ s : State, s ≠ 0 ∧ m.ModelStep s (z • s) 0 0 0) ↔ m.F z = 0 := by
  have hf : m.F z = 0 ↔ (Matrix.scalar (Fin 5) z - m.transition).det = 0 := by
    rw [← Matrix.eval_charpoly, transition_charpoly, div_eq_zero_iff, or_iff_left m.nonzero_b]
  rw [hf, ← Matrix.exists_mulVec_eq_zero_iff]
  have hscalar (s : State) : (Matrix.scalar (Fin 5) z) *ᵥ s = z • s := by
    funext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rfl
  simp only [modelStep_iff, forcing_zero, add_zero, Matrix.sub_mulVec, hscalar, sub_eq_zero]

end
end BLP.Params
