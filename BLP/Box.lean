import BLP.Cutoff

/-! Extremal corner test for a rectangular set of lag and discount parameters. -/
namespace BLP.Params
noncomputable section
set_option maxHeartbeats 800000
def odds (x : ℝ) := (1-x)/x
def weights (x y z : ℝ) := x*y+z*(x+y+x*y)
def disc (x y z : ℝ) := (weights x y z)^2+x*y*(x+y)+z*(x+y+x*y)*(x+y+z)
def bound (x y z : ℝ) := x+y+z+2*weights x y z+2*Real.sqrt (disc x y z)

theorem odds_anti {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    odds y ≤ odds x := by
  rw [odds, odds, div_le_div_iff₀ hy hx]
  linarith

theorem bound_mono {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ax : x ≤ X) (ay : y ≤ Y) (az : z ≤ Z) : bound x y z ≤ bound X Y Z := by
  have hX := hx.trans ax
  have hY := hy.trans ay
  have hZ := hz.trans az
  unfold bound disc weights
  gcongr

theorem cutoff_rep (m : Params) :
    m.cutoff = 1-bound (odds m.h) (odds m.g) (odds m.r) := by
  let x := odds m.h
  let y := odds m.g
  let z := odds m.r
  have h := m.hh
  have g := m.hg
  have r := m.hr
  have hp := m.prod_bounds.1
  have h1 : m.prodLag*(x+y+z)=1-m.prodLag-m.gapN := by
    unfold gapN pairs prodLag x y z odds
    field_simp
    ring
  have h2 : m.prodLag*weights x y z = m.gapN := by
    unfold weights gapN pairs prodLag x y z odds
    field_simp
    ring
  have h3 : m.prodLag*(x*y*z)=m.gapE := by
    unfold gapE prodLag x y z odds
    field_simp
  have hd : m.gapRad=m.prodLag^2*disc x y z := by
    have u : 1-m.prodLag=m.prodLag*(x+y+z)+m.gapN := by linarith only [h1]
    unfold gapRad
    rw [u,← h2,← h3]
    unfold disc weights
    ring
  have he : Real.sqrt m.gapRad = m.prodLag*Real.sqrt (disc x y z) := by
    rw [hd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  change m.cutoff = 1-bound x y z
  unfold cutoff bound
  congr 1
  rw [div_eq_iff hp.ne',he]
  linarith only [h1,h2]

theorem cutoff_mono (m n : Params) (a : n.h ≤ m.h) (b : n.g ≤ m.g) (c : n.r ≤ m.r) :
    n.cutoff ≤ m.cutoff := by
  rw [cutoff_rep,cutoff_rep]
  exact sub_le_sub_left (bound_mono (div_nonneg (sub_nonneg.mpr m.hH.le) m.hh.le)
    (div_nonneg (sub_nonneg.mpr m.hG.le) m.hg.le) (div_nonneg (sub_nonneg.mpr m.hR.le) m.hr.le)
    (odds_anti n.hh m.hh a) (odds_anti n.hg m.hg b) (odds_anti n.hr m.hr c)) 1

/-- Require only upper bounds for persistence and a lower bound for discount.
All other model parameters are unrestricted within the original domain. -/
theorem box_exact (m : Params) : m.cutoff ≤ m.b ↔
    ∀ n : Params, n.h ≤ m.h → n.g ≤ m.g → n.r ≤ m.r → m.b ≤ n.b →
      (n.Strict ↔ n.GTP) := by
  constructor
  · intro h n a b c d
    exact n.safe_iff (n.cutoff_iff.mp (((m.cutoff_mono n a b c).trans h).trans d))
  · intro H
    apply m.cutoff_robustness.mpr
    rintro n ⟨a,b,c,d⟩
    exact H n a.le b.le c.le d.ge


/-- A certificate over a continuum. The upper corner fails the simpler product comparison. -/
theorem cube_997 (n : Params) (a : n.h ≤ 997/1000) (b : n.g ≤ 997/1000)
    (c : n.r ≤ 997/1000) (d : 99/100 ≤ n.b) : n.Strict ↔ n.GTP := by
  let m : Params := ⟨997/1000,997/1000,997/1000,99/100,1,1,1,0,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    one_pos,one_pos,zero_le_one,le_rfl⟩
  have h : m.Safe := by
    norm_num [Safe, gapL, gapZ, gapE, pairs, prodLag, m]
  exact m.box_exact.mp (m.cutoff_iff.mpr h) n a b c d

theorem cube_9971 :
    ∃ n : Params, n.h = 9971/10000 ∧ n.g = 9971/10000 ∧ n.r = 9971/10000 ∧
      n.b = 99/100 ∧ n.y = 0 ∧ 1 < n.p ∧ n.GTP ∧
      n.inside = 1 ∧ n.onCircle = 0 ∧ n.outside = 4 := by
  let m : Params := ⟨9971/10000,9971/10000,9971/10000,99/100,1,1,1,0,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    one_pos,one_pos,zero_le_one,le_rfl⟩
  have h : ¬m.Safe := by
    norm_num [Safe, gapL, gapZ, gapE, pairs, prodLag, m]
  obtain ⟨n,⟨a,b,c,d⟩,hh⟩ := m.unsafe_example h
  exact ⟨n,a,b,c,d,hh⟩

end
end BLP.Params
