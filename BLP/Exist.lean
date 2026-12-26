import BLP.ExistSpectrum
import BLP.Main
import BLP.Necessary

/-!
# Deterministic paths from all initial lag triples

A strict split makes the projection from the stable spectral subspace onto
the lag coordinates bijective. A common geometric decay rate works for every
initial history. The leading constant may vary with the history.
-/

namespace BLP.Params
noncomputable section
open Module
variable (m : BLP.Params)

/-- Coordinate projection, in the order of output, inflation and policy rate. -/
def lagProjection : State →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x i := x (i.castAdd 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection restricted to the stable subspace of this model. -/
def stableProjection : m.stablePart →ₗ[ℂ] (Fin 3 → ℂ) :=
  lagProjection.domRestrict m.stablePart

private def orbitState (v : State) (n : ℕ) : State := (m.transition.mulVecLin^n) v

private theorem orbit_initial (v : State) : m.orbitState v 0 = v := by
  rw [orbitState, pow_zero, one_apply_eq_self]

private theorem orbit_model (v : State) (n : ℕ) :
    m.ModelStep (m.orbitState v n) (m.orbitState v (n+1)) 0 0 0 := by
  rw [modelStep_iff, forcing_zero, add_zero]
  unfold orbitState
  rw [pow_succ', mul_apply_eq_comp, Matrix.mulVecLin_apply]

private theorem geometric_bounded {x : ℕ → State} {r C : ℝ}
    (hr : 0 < r) (h₁ : r < 1) (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C*r^n) : ∀ n i, ‖x n i‖ ≤ C := by
  intro n i
  have hle : C*r^n ≤ C := mul_le_of_le_one_right hC (pow_le_one₀ hr.le h₁.le)
  exact (norm_le_pi_norm _ i).trans ((hx n).trans hle)

theorem stable_projection_injective (h : m.GTP) :
    Function.Injective m.stableProjection := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨r,hr,hr',hd⟩ := m.stable_decay
  obtain ⟨C,hC,hb⟩ := hd v v.property
  have hz : ∀ i : Fin 3, (v : State) (i.castAdd 2) = 0 := fun i => congrFun hv i
  have hpath := m.jump_unique h (m.orbitState v)
    ⟨C, geometric_bounded (x := m.orbitState v) hr hr' hC hb⟩ (m.orbit_model v)
  rw [orbit_initial] at hpath
  obtain ⟨h₃,h₄⟩ := hpath (hz 0) (hz 1) (hz 2)
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · exact h₃
  · exact h₄

/-- The rank condition follows for the actual lag coordinates. -/
theorem stable_projection_bijective (hs : m.Strict) :
    Function.Bijective m.stableProjection := by
  have hi := m.stable_projection_injective (m.necessary hs)
  have he : finrank ℂ m.stablePart = finrank ℂ (Fin 3 → ℂ) := by
    rw [stable_dimension, hs.2, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

/-- Strict 3+2 split gives a geometrically converging shock-free path for
every initial history, even in the presence of Jordan blocks. -/
theorem exists_geometric (hs : m.Strict) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ l : Fin 3 → ℂ, ∃ x : ℕ → State,
      (∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C*r^n) := by
  obtain ⟨r,hr,h₁,hd⟩ := m.stable_decay
  refine ⟨r,hr,h₁,fun l => ?_⟩
  obtain ⟨v,hv⟩ := (m.stable_projection_bijective hs).2 l
  refine ⟨m.orbitState v, m.orbit_model v, ?_, hd v v.property⟩
  intro i
  rw [orbit_initial]
  exact congrFun hv i

theorem exists_homogeneous (hs : m.Strict) (l : Fin 3 → ℂ) :
    ∃ x : ℕ → State, (∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧
      (∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) := by
  obtain ⟨r,hr,h₁,hd⟩ := m.exists_geometric hs
  obtain ⟨x,hx,h₀,C,hC,hb⟩ := hd l
  exact ⟨x,hx,h₀,C,geometric_bounded hr h₁ hC hb⟩

/-- A statement using a single existence-and-uniqueness quantifier. -/
theorem unique_homogeneous (hs : m.Strict) (l : Fin 3 → ℂ) :
    ∃! x : ℕ → State, (∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0) ∧
      (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧
      (∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) := by
  obtain ⟨x,hx,h₀,C,hC⟩ := m.exists_homogeneous hs l
  refine ⟨x,⟨hx,h₀,C,hC⟩,?_⟩
  rintro y ⟨hy,k₀,D,hD⟩
  have he (i : Fin 3) := (k₀ i).trans (h₀ i).symm
  have hb : ∃ B : ℝ, ∀ n i, ‖y n i - x n i‖ ≤ B :=
    ⟨D+C, fun n i => (norm_sub_le _ _).trans (add_le_add (hD n i) (hC n i))⟩
  have hl : SameLags (y 0) (x 0) := ⟨he 0, he 1, he 2⟩
  exact funext ((m.jump_unique (m.necessary hs)).path
    (d := fun _ => 0) (u := fun _ => 0) (e := fun _ => 0) hy hx hb hl)

end
end BLP.Params
