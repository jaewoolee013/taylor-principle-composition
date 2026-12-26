import BLP.Arc
/-! Exact one-sided tests and a one-parameter phase diagram. -/
namespace BLP.Params
noncomputable section
variable (m : Params)

theorem strict_above (h : m.GTP) (hb : m.b < m.prodLag)
    {v : ℝ} (hv : 0 < v) (hj : 0 < m.J v) (hk : 0 < m.K v) : m.Strict := by
  apply m.strict_of_pass h
  intro u hu _ hz
  have huv : u < v := by
    by_contra! hle
    rcases hle.eq_or_lt with he | he
    · exact hj.ne' (he.symm ▸ hz)
    · exact (hj.trans (m.increasing_J hb hv.le he)).ne' hz
  by_contra! hn
  exact (m.K_falls_after_zero h hb hu huv hn).not_ge hk.le

theorem explosive_below (h : m.GTP) (hb : m.b < m.prodLag)
    {v : ℝ} (hv : 0 < v) (hv' : v < 2) (hj : m.J v < 0) (hk : m.K v < 0) :
    m.inside = 1 ∧ m.onCircle = 0 ∧ m.outside = 4 := by
  have hn := (m.failure_iff h hb).mpr ⟨v,hv,hv',hj.le,hk.le⟩
  have hc : m.Clear := by
    intro z hu hz
    obtain ⟨u,hu,_,hj',hk'⟩ := (m.unit_root_iff h).mp ⟨z,hu,hz⟩
    have hvu : v < u := by
      by_contra! hle
      rcases hle.eq_or_lt with he | he
      · exact hj.ne (he ▸ hj')
      · exact (m.increasing_J hb hu.le he).not_ge (hj'.symm ▸ hj.le)
    exact (m.K_falls_after_zero h hb hv hvu hk.le).ne hk'
  exact m.explosive_counts h hc (fun hp => hn (m.strict_of_pass h hp))

/-- Linear interpolation in the two feedbacks is not required. A single
algebraic witness for a crossing determines which side to test. -/
theorem boundary_at (h : m.GTP) {v : ℝ} (hv : 0 < v) (hv' : v < 2)
    (hj : m.J v = 0) (hk : m.K v = 0) :
    m.inside = 1 ∧ m.onCircle = 2 ∧ m.outside = 2 := by
  obtain ⟨z,hz,hf⟩ := (m.unit_root_iff h).mpr ⟨v,hv,hv',hj,hk⟩
  exact m.boundary_counts h (fun hc => hc z hz hf)

/-- A rational slice of the original parameter space. -/
def exampleFamily (p : ℝ) (hp : 1 < p) : Params where
  h := 9/10
  g := 9/10
  r := 9/10
  b := 1/10
  k := 89/3375
  v := 20
  p := p
  y := 0
  hh := by norm_num
  hH := by norm_num
  hg := by norm_num
  hG := by norm_num
  hr := by norm_num
  hR := by norm_num
  hb := by norm_num
  hB := by norm_num
  hk := by norm_num
  hv := by norm_num
  hp := (one_pos.trans hp).le
  hy := le_rfl

theorem example_values (p : ℝ) (hp : 1 < p) :
    (exampleFamily p hp).J (1/12) = (89/37500)*(p-272/267) ∧
    (exampleFamily p hp).K (1/12) = (623/112500)*(p-272/267) := by
  constructor <;> simp only [J,K,C2,q0,cD,cK,D,B,A,S,T,prodLag,pairs,exampleFamily] <;> ring

/-- All three root distributions, with one exact policy threshold. -/
theorem phase_diagram (p : ℝ) (hp : 1 < p) :
    let a := exampleFamily p hp
    a.GTP ∧
    (p < 272/267 → a.inside = 1 ∧ a.onCircle = 0 ∧ a.outside = 4) ∧
    (p = 272/267 → a.inside = 1 ∧ a.onCircle = 2 ∧ a.outside = 2) ∧
    (272/267 < p → a.inside = 3 ∧ a.onCircle = 0 ∧ a.outside = 2) := by
  let a := exampleFamily p hp
  have hh : a.GTP := by simpa [a,GTP,exampleFamily] using hp
  have hb : a.b < a.prodLag := by norm_num [a,prodLag,exampleFamily]
  obtain ⟨hj,hk⟩ := example_values p hp
  refine ⟨hh,?_,?_,?_⟩
  · intro hl
    apply a.explosive_below hh hb (v:=1/12) (by norm_num) (by norm_num)
    · rw [hj]; linarith
    · rw [hk]; linarith
  · intro he
    apply a.boundary_at hh (v:=1/12) (by norm_num) (by norm_num)
    · rw [hj]; linarith
    · rw [hk]; linarith
  · intro ht
    have hs := a.strict_above hh hb (v:=1/12) (by norm_num)
      (by rw [hj]; linarith) (by rw [hk]; linarith)
    have hc := a.strict_iff.mp hs
    exact ⟨hc.1,a.clear_iff_count.mp hs.1,hc.2⟩

end
end BLP.Params
