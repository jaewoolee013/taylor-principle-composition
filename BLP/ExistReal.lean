import BLP.Exist

/-!
# Real deterministic paths

The three equations without shocks are imposed on real entries. The first
two entries of the new state are the preceding state's output and inflation.
-/

namespace BLP.Params
noncomputable section
variable (m : BLP.Params)

abbrev RealState := Fin 5 → ℝ

def liftState (s : RealState) : State := fun i => (s i : ℂ)

def RealStep (s t : RealState) : Prop :=
  t 0 = s 3 ∧ t 1 = s 4 ∧
  s 3 - m.h*s 0 = (t 3 - m.h*s 3) - (1-m.h)*(t 2 - t 4) ∧
  s 4 - m.g*s 1 = m.b*(t 4 - m.g*s 4) +
    m.k*(m.v*s 3 + (s 3 - m.h*s 0)/(1-m.h)) ∧
  t 2 = m.r*s 2 + (1-m.r)*(m.p*s 4 + m.y*s 3)

theorem real_step_iff (s t : RealState) :
    m.RealStep s t ↔ m.ModelStep (liftState s) (liftState t) 0 0 0 := by
  unfold RealStep ModelStep liftState
  simp only [add_zero]
  norm_cast

private theorem step_conj {s t : State} (h : m.ModelStep s t 0 0 0) :
    m.ModelStep (fun i => (starRingEnd ℂ) (s i)) (fun i => (starRingEnd ℂ) (t i)) 0 0 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨congrArg _ h₀, congrArg _ h₁, ?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul, map_add, map_one, map_zero, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) h₂
  · simpa only [map_sub, map_mul, map_add, map_div₀, map_one, map_zero, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) h₃
  · simpa only [map_sub, map_mul, map_add, map_one, map_zero, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) h₄

/-- Every real history has a geometrically converging real solution.
The rate r can be fixed before the history is given. -/
theorem exists_real_geometric (hs : m.Strict) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ l : Fin 3 → ℝ, ∃ x : ℕ → RealState,
      (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n i, |x n i| ≤ C*r^n) := by
  obtain ⟨r,hr,h₁,hd⟩ := m.exists_geometric hs
  refine ⟨r,hr,h₁,fun l => ?_⟩
  obtain ⟨x,hx,h₀,C,hC,hb⟩ := hd (fun i => (l i : ℂ))
  let y : ℕ → State := fun n i => (starRingEnd ℂ) (x n i)
  have hy : ∀ n, m.ModelStep (y n) (y (n+1)) 0 0 0 := fun n => m.step_conj (hx n)
  have k₀ : ∀ i : Fin 3, y 0 (i.castAdd 2) = (l i : ℂ) := by
    intro i
    unfold y
    rw [h₀, Complex.conj_ofReal]
  have hx' (n : ℕ) (i : Fin 5) : ‖x n i‖ ≤ C :=
    (norm_le_pi_norm _ i).trans ((hb n).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hr.le h₁.le)))
  have hy' (n : ℕ) (i : Fin 5) : ‖y n i‖ ≤ C := by
    unfold y
    rw [Complex.norm_conj]
    exact hx' n i
  have he : y = x := (m.unique_homogeneous hs (fun i => (l i : ℂ))).unique
    ⟨hy,k₀,C,hy'⟩ ⟨hx,h₀,C,hx'⟩
  let v : ℕ → RealState := fun n i => (x n i).re
  have hl (n : ℕ) : liftState (v n) = x n := by
    funext i
    have hf : (starRingEnd ℂ) (x n i) = x n i := congrFun (congrFun he n) i
    obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp hf
    change ((x n i).re : ℂ) = x n i
    rw [ha, Complex.ofReal_re]
  refine ⟨v, ?_, ?_, C,hC, ?_⟩
  · intro n
    rw [m.real_step_iff, hl, hl]
    exact hx n
  · intro i
    unfold v
    rw [h₀, Complex.ofReal_re]
  · intro n i
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ i).trans (hb n))

/-- Boundedness alone suffices for uniqueness among real paths. -/
theorem unique_real_homogeneous (hs : m.Strict) (l : Fin 3 → ℝ) :
    ∃! x : ℕ → RealState, (∀ n, m.RealStep (x n) (x (n+1))) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧ (∃ C : ℝ, ∀ n i, |x n i| ≤ C) := by
  obtain ⟨r,hr,h₁,hd⟩ := m.exists_real_geometric hs
  obtain ⟨x,hx,h₀,C,hC,hb⟩ := hd l
  have hu (n : ℕ) (i : Fin 5) : |x n i| ≤ C :=
    (hb n i).trans (mul_le_of_le_one_right hC (pow_le_one₀ hr.le h₁.le))
  refine ⟨x,⟨hx,h₀,C,hu⟩,?_⟩
  rintro y ⟨hy,k₀,D,hD⟩
  have he : (fun n => liftState (y n)) = (fun n => liftState (x n)) := by
    apply (m.unique_homogeneous hs (fun i => (l i : ℂ))).unique
    · refine ⟨fun n => (m.real_step_iff _ _).mp (hy n), fun i => congrArg _ (k₀ i), D, ?_⟩
      intro n i
      simpa only [liftState, Complex.norm_real, Real.norm_eq_abs] using hD n i
    · refine ⟨fun n => (m.real_step_iff _ _).mp (hx n), fun i => congrArg _ (h₀ i), C, ?_⟩
      intro n i
      simpa only [liftState, Complex.norm_real, Real.norm_eq_abs] using hu n i
  funext n i
  exact Complex.ofReal_inj.mp (congrFun (congrFun he n) i)

end
end BLP.Params
