import BLP.Superpose
/-! Existence with arbitrary integrable, initially known random lags. -/
namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → MeasurableSpace Ω} {m : Params}

structure Initial (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (A : Ω → ℝ) : Prop where
  int : Integrable A μ
  known : AEStronglyMeasurable[G 0] A μ

private def scaledPath (A : Ω → ℝ) (x : ℕ → RealState) (i : Fin 5) : Series Ω :=
  fun t ω => A ω * x t i

private theorem initial_known {A : Ω → ℝ} (hg : Monotone G) (hi : Initial μ G A)
    (x : ℕ → RealState) (i : Fin 5) (t n : ℕ) :
    AEStronglyMeasurable[G t] (scaledPath A x i n) μ :=
  (hi.known.mono (hg (Nat.zero_le t))).mul_const _

private theorem scaled_obs {A : Ω → ℝ} (hg : Monotone G) (hi : Initial μ G A)
    (x : ℕ → RealState) (i : Fin 5) : Observed μ G (scaledPath A x i) :=
  ⟨fun _ => hi.int.mul_const _, fun t => initial_known hg hi x i t t,
    fun t => initial_known hg hi x i t (t+1)⟩

variable [IsProbabilityMeasure μ]

private theorem lift_history {A : Ω → ℝ} (hm : m.Strict) (hg : Monotone G)
    (hG : ∀ t, G t ≤ M) (hi : Initial μ G A) (l : Fin 3 → ℝ) :
    m.Solves μ G 0 0 0 (fun ω => A ω * l 0) (fun ω => A ω * l 1) (fun ω => A ω * l 2) := by
  obtain ⟨x,⟨hs,hl,C,hC⟩,_⟩ := m.unique_real_homogeneous hm l
  have hobs := scaled_obs hg hi x
  refine ⟨scaledPath A x 0,scaledPath A x 1,scaledPath A x 2,
    ⟨hobs 0,hobs 1,hobs 2,?_⟩,?_,?_,?_,?_⟩
  · intro t
    have he (i : Fin 5) :
        μ[scaledPath A x i (t+2) | G t] =ᵐ[μ] scaledPath A x i (t+2) :=
      condExp_of_aestronglyMeasurable' (hG t) (initial_known hg hi x i t (t+2))
        ((hobs i).integrable _)
    filter_upwards [he 0,he 1] with ω hy hp
    rw [hy,hp]
    obtain ⟨e0,e1,e2,e3,e4⟩ := hs t
    simp only [scaledPath, Pi.zero_apply, add_zero, (hs (t+1)).1,(hs (t+1)).2.1,e0,e1]
    exact ⟨by linear_combination A ω * e2, by linear_combination A ω * e3,
      by linear_combination A ω * e4⟩
  · have bound (t : ℕ) (i : Fin 5) :
        (∫ ω, |scaledPath A x i t ω| ∂μ) ≤ (∫ ω, |A ω| ∂μ) * C := by
      simp only [scaledPath,abs_mul,integral_mul_const]
      exact mul_le_mul_of_nonneg_left (hC t i) (integral_nonneg (fun _ => abs_nonneg _))
    exact ⟨_, fun t => ⟨bound t 0,bound t 1,bound t 2⟩⟩
  · exact funext (fun ω => congrArg (fun a => A ω * a) (hl 0))
  · exact funext (fun ω => congrArg (fun a => A ω * a) (hl 1))
  · exact funext (fun ω => congrArg (fun a => A ω * a) (hl 2))

theorem from_history (hm : m.Strict) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    {A B C : Ω → ℝ} (ha : Initial μ G A) (hb : Initial μ G B) (hc : Initial μ G C) :
    m.Solves μ G 0 0 0 A B C := by
  have a := lift_history hm hg hG ha ![1,0,0]
  have b := lift_history hm hg hG hb ![0,1,0]
  have c := lift_history hm hg hG hc ![0,0,1]
  simpa [show (fun _ : Ω => (0:ℝ)) = 0 from rfl] using (a.plus b).plus c

end
end BLP.Params
