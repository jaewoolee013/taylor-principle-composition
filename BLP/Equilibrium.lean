import BLP.Impulse
import BLP.Initial
import BLP.Convolution
import BLP.Main
import BLP.Results

/-! Existence and uniqueness for the original equations on a common probability space. -/
namespace BLP.Params
noncomputable section
open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {m : Params}

private theorem one_input (hs : m.Strict) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    {X : Series Ω} {a : ℝ} (ha : |a| < 1) (hx : ARMean μ G X a)
    (hb : momentOne μ X) (d u e : ℝ) :
    m.Solves μ G (timesSeries d X) (timesSeries u X) (timesSeries e X) 0 0 0 := by
  obtain ⟨x,hi⟩ := m.exists_impulse hs a d u e ha 0
  obtain ⟨Y,P,R,he,hb,h0⟩ := convolve hg hG ha hx hb hi
  exact ⟨Y,P,R,he,hb,funext fun ω => (h0 ω).1,funext fun ω => (h0 ω).2.1,
    funext fun ω => (h0 ω).2.2⟩

omit M in
private theorem times_zero (X : Series Ω) : timesSeries 0 X = 0 := by
  funext t ω
  simp [timesSeries]

omit M in
private theorem times_one (X : Series Ω) : timesSeries 1 X = X := by
  funext t ω
  simp [timesSeries]

variable {A B C : Ω → ℝ} {d u e : Series Ω} {rd ru : ℝ}

theorem strict_exists (hs : m.Strict) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (ha : Initial μ G A) (hb : Initial μ G B) (hc : Initial μ G C)
    (hrd : |rd| < 1) (hru : |ru| < 1)
    (hd : ARMean μ G d rd) (hu : ARMean μ G u ru) (he : ARMean μ G e 0)
    (bd : momentOne μ d) (bu : momentOne μ u) (be : momentOne μ e) :
    m.Solves μ G d u e A B C := by
  have xd := one_input hs hg hG hrd hd bd 1 0 0
  have xu := one_input hs hg hG hru hu bu 0 1 0
  have xe := one_input hs hg hG (by norm_num : |(0:ℝ)| < 1) he be 0 0 1
  simpa only [times_zero,times_one,add_zero,zero_add] using
    (((from_history hs hg hG ha hb hc).plus xd).plus xu).plus xe

/-- All three innovations may be dependent. Initial lags are given, integrable
and known. The conclusion concerns indistinguishability at all natural dates. -/
theorem strict_unique_equilibrium (hs : m.Strict) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (ha : Initial μ G A) (hb : Initial μ G B) (hc : Initial μ G C)
    (hrd : |rd| < 1) (hru : |ru| < 1)
    (hd : ARMean μ G d rd) (hu : ARMean μ G u ru) (he : ARMean μ G e 0)
    (bd : momentOne μ d) (bu : momentOne μ u) (be : momentOne μ e) :
    ∃ Y P R : Series Ω, m.RealEquilibrium μ G Y P R d u e ∧ FirstMoments μ Y P R ∧
      Y 0 = A ∧ P 0 = B ∧ R 0 = C ∧
      ∀ Y' P' R' : Series Ω, m.RealEquilibrium μ G Y' P' R' d u e →
        FirstMoments μ Y' P' R' → Y' 0 =ᵐ[μ] A → P' 0 =ᵐ[μ] B → R' 0 =ᵐ[μ] C →
        ∀ᵐ ω ∂μ, ∀ t, Y t ω = Y' t ω ∧ P t ω = P' t ω ∧ R t ω = R' t ω := by
  obtain ⟨Y,P,R,hh,hbnd,hy,hp,hr⟩ :=
    strict_exists hs hg hG ha hb hc hrd hru hd hu he bd bu be
  refine ⟨Y,P,R,hh,hbnd,hy,hp,hr,?_⟩
  intro Y' P' R' hh' hbnd' hy' hp' hr'
  exact m.no_indeterminacy (m.necessary hs) hg hG hh hh' hbnd hbnd'
    (by rw [hy]; exact hy'.symm) (by rw [hp]; exact hp'.symm) (by rw [hr]; exact hr'.symm)

end
end BLP.Params
