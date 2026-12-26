import BLP.Cutoff
import BLP.Determinacy
import BLP.Equilibrium

/-! Uniformity over the policy and private-sector coefficients and, for
the symmetric case, over the discount factor as well. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

theorem cutoff_determinate :
    m.cutoff ≤ m.b ↔ ∀ n : Params, m.SamePersistence n → (n.Determinate ↔ n.GTP) := by
  simp only [← strict_iff_determinate,cutoff_robustness]

theorem all_discounts :
    m.cutoff ≤ 0 ↔ ∀ n : Params, n.h = m.h → n.g = m.g → n.r = m.r →
      (n.Determinate ↔ n.GTP) := by
  have he (n : Params) (hh : n.h = m.h) (hg : n.g = m.g) (hr : n.r = m.r) :
      n.cutoff = m.cutoff := by
    simp only [cutoff,gapRad,gapN,gapE,prodLag,pairs,hh,hg,hr]
  constructor
  · intro h n hh hg hr
    apply n.cutoff_determinate.mp ((he n hh hg hr).le.trans (h.trans n.hb.le))
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro h
    by_contra! hn
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hn zero_lt_one)
    obtain ⟨hlt,hB⟩ := lt_min_iff.mp hb'
    let n : Params := { m with b := b, hb := hb, hB := hB }
    have hcut : n.cutoff ≤ n.b := by
      apply n.cutoff_determinate.mpr
      rintro w ⟨hh,hg,hr,_⟩
      exact h w hh hg hr
    exact hlt.not_ge hcut

theorem symmetric_cutoff (hg : m.g = m.h) (hr : m.r = m.h) :
    m.cutoff ≤ 0 ↔ 4*m.h^2 ≤ 3 := by
  have hp := m.prod_bounds.1
  have he := Real.sq_sqrt ((sq_nonneg m.gapN).trans m.rad_strict.le)
  have h₁ : m.cutoff ≤ 0 ↔ 3*m.h^2-2 ≤ 2*Real.sqrt m.gapRad := by
    unfold cutoff
    rw [sub_nonpos,le_div_iff₀ hp]
    have hi : 2*m.prodLag-1-m.gapN = 3*m.h^2-2 := by
      unfold gapN pairs; rw [hg,hr]; ring
    constructor <;> intro h <;> linarith
  have h₂ : (3*m.h^2-2)^2 - 4*m.gapRad = m.h^4*(4*m.h^2-3) := by
    unfold gapRad gapN gapE prodLag pairs; rw [hg,hr]; ring
  have hh := m.hh
  have hx : 0 < m.h^4 := by positivity
  rw [h₁]
  constructor
  · intro h
    by_contra! hn
    have hz := mul_self_le_mul_self (by linarith only [hn] : 0 ≤ 3*m.h^2-2) h
    linarith only [hz,he,h₂,mul_pos hx (sub_pos.mpr hn)]
  · intro h
    by_contra! hn
    have hz := mul_self_lt_mul_self (by positivity : 0 ≤ 2*Real.sqrt m.gapRad) hn
    linarith only [hz,he,h₂,mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr h)]

theorem symmetric_uniform (hg : m.g = m.h) (hr : m.r = m.h) :
    4*m.h^2 ≤ 3 ↔ ∀ n : Params, n.h = m.h → n.g = m.h → n.r = m.h →
      (n.Determinate ↔ n.GTP) := by
  rw [← m.symmetric_cutoff hg hr, m.all_discounts, hg, hr]

end
end BLP.Params
