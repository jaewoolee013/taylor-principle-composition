import BLP.ImpulseDefs

/-! Addition and lifting of initial histories on the given filtered space. -/
namespace BLP.Params
noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → MeasurableSpace Ω} {m : Params}
    {Y P R d u e Y' P' R' d' u' e' : Series Ω}

theorem Observed.plus (h : Observed μ G Y) (h' : Observed μ G Y') : Observed μ G (Y+Y') :=
  ⟨fun i => (h.integrable i).add (h'.integrable i),
   fun i => (h.lag i).add (h'.lag i),fun i => (h.now i).add (h'.now i)⟩

theorem RealEquilibrium.plus (h : m.RealEquilibrium μ G Y P R d u e)
    (h' : m.RealEquilibrium μ G Y' P' R' d' u' e') :
    m.RealEquilibrium μ G (Y+Y') (P+P') (R+R') (d+d') (u+u') (e+e') := by
  refine ⟨h.output.plus h'.output,h.inflation.plus h'.inflation,h.rate.plus h'.rate,?_⟩
  intro t
  filter_upwards [h.law t,h'.law t,condExp_add (m := G t) (h.output.integrable (t+2))
    (h'.output.integrable (t+2)),condExp_add (m := G t) (h.inflation.integrable (t+2))
    (h'.inflation.integrable (t+2))] with ω h₁ h₂ h₃ h₄
  obtain ⟨a,b,c⟩ := h₁
  obtain ⟨f,g,k⟩ := h₂
  simp only [Pi.add_apply, h₃, h₄]
  exact ⟨by linear_combination a+f, by linear_combination b+g, by linear_combination c+k⟩

private theorem abs_sum {x y : Ω → ℝ} (hx : Integrable x μ) (hy : Integrable y μ) :
    (∫ ω, |x ω + y ω| ∂μ) ≤ (∫ ω, |x ω| ∂μ) + ∫ ω, |y ω| ∂μ := by
  rw [← integral_add hx.abs hy.abs]
  exact integral_mono (hx.add hy).abs (hx.abs.add hy.abs) (fun _ => abs_add_le _ _)

theorem FirstMoments.plus (h : m.RealEquilibrium μ G Y P R d u e)
    (h' : m.RealEquilibrium μ G Y' P' R' d' u' e')
    (b : FirstMoments μ Y P R) (b' : FirstMoments μ Y' P' R') :
    FirstMoments μ (Y+Y') (P+P') (R+R') := by
  obtain ⟨C,hc⟩ := b
  obtain ⟨D,hd⟩ := b'
  refine ⟨C+D, fun i => ?_⟩
  exact ⟨(abs_sum (h.output.integrable i) (h'.output.integrable i)).trans
    (add_le_add (hc i).1 (hd i).1),
    (abs_sum (h.inflation.integrable i) (h'.inflation.integrable i)).trans
    (add_le_add (hc i).2.1 (hd i).2.1),
    (abs_sum (h.rate.integrable i) (h'.rate.integrable i)).trans
    (add_le_add (hc i).2.2 (hd i).2.2)⟩

def Solves (m : Params) (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω)
    (d u e : Series Ω) (a b c : Ω → ℝ) : Prop :=
  ∃ Y P R : Series Ω, m.RealEquilibrium μ G Y P R d u e ∧ FirstMoments μ Y P R ∧
      Y 0 = a ∧ P 0 = b ∧ R 0 = c

theorem Solves.plus {a b c a' b' c' : Ω → ℝ}
    (s : m.Solves μ G d u e a b c) (s' : m.Solves μ G d' u' e' a' b' c') :
    m.Solves μ G (d+d') (u+u') (e+e') (a+a') (b+b') (c+c') := by
  obtain ⟨Y,P,R,h,b,rfl,rfl,rfl⟩ := s
  obtain ⟨Y',P',R',h',b',rfl,rfl,rfl⟩ := s'
  exact ⟨Y+Y',P+P',R+R',h.plus h',FirstMoments.plus h h' b b',rfl,rfl,rfl⟩

end
end BLP.Params
