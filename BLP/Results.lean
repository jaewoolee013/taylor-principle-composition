import BLP.Policy
import BLP.Necessary

/-! Exact classification and monotone comparative statics. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

/-- WP 152, (13) ⇒ (14), is necessary as well as sufficient for (7). -/
theorem exact_wp : m.WPTest ↔ (m.inside = 3 ∧ m.outside = 2) := by
  rw [m.wpTest_iff, ← m.strict_iff]
  exact ⟨fun ⟨h,hp⟩ => m.strict_of_pass h hp,
    fun hs => ⟨m.necessary hs,m.pass_of_strict (m.necessary hs) hs⟩⟩

theorem product_iff (hb : m.prodLag ≤ m.b) : m.Strict ↔ m.GTP :=
  ⟨m.necessary, fun h => m.product_strict h hb⟩

theorem order_iff (hb : m.h ≤ m.b ∨ m.g ≤ m.b ∨ m.r ≤ m.b) : m.Strict ↔ m.GTP := by
  apply m.product_iff
  obtain ⟨_,hh,hg,hr⟩ := m.prod_bounds
  rcases hb with he | he | he
  · exact hh.le.trans he
  · exact hg.le.trans he
  · exact hr.le.trans he

theorem policy_mono {p y : ℝ} {hp : 0 ≤ p} {hy : 0 ≤ y}
    (hs : m.Strict) (h₁ : m.p ≤ p) (h₂ : m.y ≤ y) :
    (m.policyAt p y hp hy).Strict :=
  m.policy_mono_gtp (m.necessary hs) hs h₁ h₂

theorem explosive_counts (h : m.GTP) (hc : m.Clear) (hf : ¬m.Pass) :
    m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4 := by
  obtain ⟨hi,hi'⟩ := m.inside_bounds h
  have ht := m.two_impossible h hc
  have hn : m.inside ≠ 3 := fun he => hf (m.pass_of_strict h ⟨hc,he⟩)
  have hb := m.clear_iff_count.mp hc
  have ha := m.root_partition
  omega

/-- Exactly the three possible root distributions, with multiplicity. -/
theorem trichotomy (h : m.GTP) :
    (m.inside = 3 ∧ m.onCircle = 0 ∧ m.outside = 2) ∨
    (m.inside = 1 ∧ m.onCircle = 2 ∧ m.outside = 2) ∨
    (m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4) := by
  by_cases hc : m.Clear
  · by_cases hp : m.Pass
    · have hs := m.strict_iff.mp (m.strict_of_pass h hp)
      exact Or.inl ⟨hs.1,m.clear_iff_count.mp hc,hs.2⟩
    · exact Or.inr (Or.inr (m.explosive_counts h hc hp))
  · exact Or.inr (Or.inl (m.boundary_counts h hc))

end
end BLP.Params
