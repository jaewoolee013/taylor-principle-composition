import BLP
open BLP BLP.Params
open MeasureTheory Filter
open scoped MeasureTheory
set_option autoImplicit false

-- Match the quantifiers independently and expand the long-run inequality.
example (m : Params)
    (h : 1 < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y)
    {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → MeasurableSpace Ω) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (Y P R Y' P' R' d u e : ℕ → Ω → ℝ)
    (hx : m.RealEquilibrium μ G Y P R d u e)
    (hy : m.RealEquilibrium μ G Y' P' R' d u e)
    (hb : FirstMoments μ Y P R) (hb' : FirstMoments μ Y' P' R')
    (hY : Y 0 =ᵐ[μ] Y' 0) (hP : P 0 =ᵐ[μ] P' 0) (hR : R 0 =ᵐ[μ] R' 0) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = Y' t ω ∧ P t ω = P' t ω ∧ R t ω = R' t ω :=
  m.no_indeterminacy h hg hG hx hy hb hb' hY hP hR

example (m : Params) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 2*Real.pi → m.wpSine t = 0 → 0 < m.wpCosine t) ↔
    (m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1)).card = 3 ∧
    (m.transition.charpoly.roots.filter (fun z => 1 < ‖z‖)).card = 2 :=
  m.exact_wp

#print BLP.Params
#print BLP.Params.RealEquilibrium
#print BLP.Params.FirstMoments
#print BLP.Params.ModelStep
#print BLP.Params.GTP
#print BLP.Params.WPTest
#check @no_indeterminacy
#check @exact_wp
#check @phase_diagram

example (m : Params) :
    m.WPTest ↔ ∀ l : Fin 3 → ℝ, ∃ x : ℕ → RealState, m.BPath l x ∧
      Tendsto x atTop (nhds 0) ∧ ∀ y : ℕ → RealState, m.BPath l y → y = x :=
  m.wp_iff_determinate

example (m : Params) (hg : m.g = m.h) (hr : m.r = m.h) :
    4*m.h^2 ≤ 3 ↔ ∀ n : Params, n.h = m.h → n.g = m.h → n.r = m.h →
      (n.Determinate ↔ n.GTP) := m.symmetric_uniform hg hr

#print BLP.Params.BPath
#print BLP.Params.Determinate
#print BLP.Params.ARMean
#print BLP.Params.Initial
#print BLP.Params.SamePersistence
#print BLP.Params.cutoff
#check @strict_unique_equilibrium
#check @cutoff_determinate
#check @any_discount
example (m : Params) : m.cutoff ≤ m.b ↔
    ∀ n : Params, n.h ≤ m.h → n.g ≤ m.g → n.r ≤ m.r → m.b ≤ n.b →
        ((n.Clear ∧ n.inside = 3) ↔ 1 < n.p + (1-n.g)*(1-n.b)/(n.k*(n.v+1))*n.y) :=
  m.box_exact
#print BLP.Params.bound
#print BLP.Params.disc
#check @cube_997
#check @cube_9971
#print BLP.Params.stress
#print BLP.Params.stick
#print BLP.Params.unbounded_response
example (T ε : ℝ) (he : 0 < ε) :
    ∃ (m : Params) (a : ℝ), 0 < a ∧ a < 1 ∧ 1-ε < m.b ∧ 99/100 ≤ m.b ∧
      m.k = (1-a*m.b)*(1-a)/(a*(1+8*m.v)) ∧ m.v = 1 ∧ m.p = 3/2 ∧ m.y = 1/8 ∧
      T < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y ∧
      1 < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y ∧
      m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4 :=
    unbounded_response T he

#check @slope_iff
#check @calvo_slope
example (m : Params) (a : ℝ) (ha : 0 < a) (hb : 99/100 ≤ m.b)
    (hc : a ≤ 97/100) (hv : m.v ≤ 6)
    (hk : m.k = (1-a*m.b)*(1-a)/(a*(1+8*m.v))) :
    (m.Clear ∧ m.inside = 3) ↔ 1 < m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y :=
  m.calvo_iff ha hb hc hv hk

#print BLP.Params.response
#print BLP.Params.allRules
#print BLP.Params.policyAt
#check @BLP.Params.slope_interval
#check @BLP.Params.paired_rules
example (m : Params) {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hs : m.Strict)
    (hg : m.p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*m.y ≤ p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*y)
    (ho : m.y ≤ y) : (m.policyAt p y hp hy).Strict := m.composition hp hy hs hg ho
example (m : Params) (hb : m.b < m.prodLag) :
    (∀ (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y),
    1 < p + (1-m.g)*(1-m.b)/(m.k*(m.v+1))*y → (m.policyAt p y hp hy).Strict) ↔
    0 ≤ m.polyBand m.k := m.policy_band hb
example (m : Params) {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → MeasurableSpace Ω) (hg : Monotone G) (hG : ∀ t, G t ≤ M)
    (Y P R e : ℕ → Ω → ℝ)
    (hc : m.onCircle = 0) (hi : m.inside = 1)
    (hs : m.RealEquilibrium μ G Y P R 0 0 e) (hb : FirstMoments μ Y P R)
    (he : ARMean μ G e 0) (hY : Y 0 =ᵐ[μ] 0) (hP : P 0 =ᵐ[μ] 0) (hR : R 0 =ᵐ[μ] 0) :
    e 0 =ᵐ[μ] 0 := surprise_obstruction (m.clear_iff_count.mpr hc) hi hg hG hs hb he hY hP hR
