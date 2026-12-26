import BLP.Boundary
import BLP.Results

/-! A definition of strict determinacy using real economic paths only.
No Taylor, genericity, or off-circle hypothesis is imposed in the equivalence. -/
namespace BLP.Params
noncomputable section
open Module Filter Topology
variable (m : Params)

def BPath (l : Fin 3 → ℝ) (x : ℕ → RealState) : Prop :=
  (∀ n, m.RealStep (x n) (x (n+1))) ∧
  (∀ i : Fin 3, x 0 (i.castAdd 2) = l i) ∧ (∃ C : ℝ, ∀ n i, |x n i| ≤ C)

def Determinate : Prop :=
  ∀ l : Fin 3 → ℝ, ∃ x : ℕ → RealState, m.BPath l x ∧ Tendsto x atTop (𝓝 0) ∧
    ∀ y : ℕ → RealState, m.BPath l y → y = x

theorem strict_determinate (hs : m.Strict) : m.Determinate := by
  intro l
  obtain ⟨r,hr,hr',hx⟩ := m.exists_real_geometric hs
  obtain ⟨x,h,h0,C,hC,hb⟩ := hx l
  have hu : m.BPath l x := ⟨h,h0,C,fun n i => (hb n i).trans
    (mul_le_of_le_one_right hC (pow_le_one₀ hr.le hr'.le))⟩
  refine ⟨x,hu,?_,fun y hy => (m.unique_real_homogeneous hs l).unique hy hu⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero_norm _ ht
  intro n
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C*r^n)).mpr fun i =>
    (Real.norm_eq_abs _).le.trans (hb n i)

private theorem clear_of_det (h : m.Determinate) : m.Clear := by
  by_contra hc
  obtain ⟨x,hx,hb,hn⟩ := m.boundary_not_tendsto hc
  obtain ⟨y,_,ht,hy⟩ := h (fun i => x 0 (i.castAdd 2))
  exact hn (by rw [hy x ⟨hx,fun _ => rfl,hb⟩]; exact ht)

-- Helpers local to this converse. Neither uses the forward implication.
private theorem bounded_start {x : ℕ → State}
    (hx : ∀ n, m.ModelStep (x n) (x (n+1)) 0 0 0)
    (hb : ∃ C : ℝ, ∀ n i, ‖x n i‖ ≤ C) : x 0 ∈ m.boundedPart := by
  obtain ⟨C,hC⟩ := hb
  have hC' := (norm_nonneg _).trans (hC 0 0)
  refine ⟨C, fun n => ?_⟩
  have ht : (m.transition.mulVecLin^n) (x 0) = x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hx n
      rw [modelStep_iff, forcing_zero, add_zero] at hs
      rw [pow_succ', mul_apply_eq_comp, ih, Matrix.mulVecLin_apply, hs]
  rw [ht]
  exact (pi_norm_le_iff_of_nonneg hC').mpr (hC n)

private theorem real_part_step {s t : State} (h : m.ModelStep s t 0 0 0) :
    m.RealStep (fun i => (s i).re) (fun i => (t i).re) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hdiv (z : ℂ) : (z/(1-m.h)).re = z.re/(1-m.h) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  refine ⟨congrArg Complex.re h1, congrArg Complex.re h2, ?_, ?_, ?_⟩
  · simpa [Complex.mul_re] using congrArg Complex.re h3
  · simpa only [add_zero, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hdiv] using congrArg Complex.re h4
  · simpa [Complex.mul_re] using congrArg Complex.re h5

private theorem det_surjects (h : m.Determinate) :
    Function.Surjective (lagProjection.domRestrict m.boundedPart) := by
  have lift (l : Fin 3 → ℝ) : ∃ v : m.boundedPart, ∀ i : Fin 3,
      (v : State) (i.castAdd 2) = (l i : ℂ) := by
    obtain ⟨x,⟨hx,h0,C,hb⟩,_⟩ := h l
    have hs := m.bounded_start (x:=fun n => liftState (x n))
      (fun n => (m.real_step_iff _ _).mp (hx n))
      ⟨C,fun n i => by simpa only [liftState,Complex.norm_real,Real.norm_eq_abs] using hb n i⟩
    exact ⟨⟨_,hs⟩,fun i => congrArg Complex.ofReal (h0 i)⟩
  intro l
  obtain ⟨v,hv⟩ := lift (fun i => (l i).re)
  obtain ⟨w,hw⟩ := lift (fun i => (l i).im)
  refine ⟨v + Complex.I • w,?_⟩
  funext i
  change (v : State) (i.castAdd 2) + Complex.I*(w : State) (i.castAdd 2) = l i
  rw [hv,hw,mul_comm,Complex.re_add_im]

private theorem det_injects (h : m.Determinate) :
    Function.Injective (lagProjection.domRestrict m.boundedPart) := by
  have zero_re (v : m.boundedPart) (hv : lagProjection.domRestrict m.boundedPart v = 0)
      (j : Fin 5) : ((v : State) j).re = 0 := by
    let z (n : ℕ) : State := (m.transition.mulVecLin^n) v
    have hz : z 0 = (v : State) := by unfold z; rw [pow_zero,one_apply_eq_self]
    have hs (n : ℕ) : m.ModelStep (z n) (z (n+1)) 0 0 0 := by
      rw [modelStep_iff, forcing_zero, add_zero]
      unfold z
      rw [pow_succ', mul_apply_eq_comp, Matrix.mulVecLin_apply]
    let x (n : ℕ) (i : Fin 5) := (z n i).re
    obtain ⟨D,hD⟩ := v.property
    have hx : m.BPath 0 x := by
      refine ⟨fun n => m.real_part_step (hs n),?_,D,fun n i =>
        (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (z n) i).trans (hD n))⟩
      intro i
      have e : (v : State) (i.castAdd 2) = 0 := congrFun hv i
      simp only [x,hz,e,Complex.zero_re,Pi.zero_apply]
    obtain ⟨y,_,_,hy⟩ := h 0
    have h0 : m.BPath 0 0 := by
      refine ⟨fun n => ?_,fun _ => rfl,0,fun n i => le_of_eq (by simp)⟩
      simp [RealStep]
    have e : x = 0 := (hy x hx).trans (hy 0 h0).symm
    rw [← hz]
    exact congrFun (congrFun e 0) j
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  funext j
  have h₁ := zero_re v hv j
  have h₂ := zero_re (Complex.I • v) (by rw [map_smul,hv,smul_zero]) j
  change (Complex.I * (v : State) j).re = 0 at h₂
  apply Complex.ext
  · exact h₁
  · simpa using h₂

theorem strict_iff_determinate : m.Strict ↔ m.Determinate := by
  refine ⟨m.strict_determinate,fun h => ?_⟩
  have hc := m.clear_of_det h
  have he := (LinearEquiv.ofBijective _ ⟨m.det_injects h,m.det_surjects h⟩).finrank_eq
  rw [m.bounded_dimension hc, Module.finrank_pi, Fintype.card_fin] at he
  exact ⟨hc,he⟩

theorem wp_iff_determinate : m.WPTest ↔ m.Determinate :=
  m.exact_wp.trans (m.strict_iff.symm.trans m.strict_iff_determinate)

end
end BLP.Params
