import BLP.Sharp
/-! Discounting alone cannot rule out failure, even at discounts near one. -/
namespace BLP.Params
noncomputable section

theorem near_unit_unsafe (m : Params)
    (hh : m.h = (15+m.b)/16) (hg : m.g = m.h) (hr : m.r = m.h) : ¬m.Safe := by
  have hb := m.hb
  have hB := sub_pos.mpr m.hB
  unfold Safe
  push Not
  refine ⟨?_,?_,?_⟩
  · have hp : 0 < 3375-46*m.b-m.b^2 := by
      linarith only [m.hB,mul_lt_of_lt_one_right hb m.hB]
    rw [← sub_pos, show m.prodLag-m.b =
       (1-m.b)*(3375-46*m.b-m.b^2)/4096 by unfold prodLag; rw [hg,hr,hh]; ring]
    positivity
  · rw [show m.gapL = (1-m.b)*(m.b+12)*(m.b+15)^2/4096 by
      unfold gapL prodLag pairs; rw [hg,hr,hh]; ring]
    positivity
  · rw [← sub_pos, show m.gapL^2-4*m.prodLag*m.gapZ =
        (1-m.b)^2*(m.b+15)^3*(m.b^3+47*m.b^2+676*m.b+1980)/16777216 by
      unfold gapL gapZ gapE prodLag pairs; rw [hg,hr,hh]; ring]
    positivity

theorem any_discount (b : ℝ) (hb : 0 < b) (hB : b < 1) :
    ∃ n : Params, n.b = b ∧ n.h = (15+b)/16 ∧ n.g = n.h ∧ n.r = n.h ∧
      n.y = 0 ∧ 1 < n.p ∧ n.GTP ∧ n.inside = 1 ∧ n.onCircle = 0 ∧ n.outside = 4 := by
  have hx : 0 < (15+b)/16 := by positivity
  have ht : (15+b)/16 < 1 := by linarith
  let x := (15+b)/16
  let m : Params := ⟨x,x,x,b,1,1,1,0,hx,ht,hx,ht,hx,ht,hb,hB,
    one_pos,one_pos,zero_le_one,le_rfl⟩
  obtain ⟨n,⟨hh,hg,hr,hb'⟩,h⟩ := m.unsafe_example (m.near_unit_unsafe rfl rfl rfl)
  exact ⟨n,hb',hh,hg.trans hh.symm,hr.trans hh.symm,h⟩

end
end BLP.Params
