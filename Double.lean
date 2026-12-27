import BLP.Jump
import BLP.Results
/- A repeated exterior root at 2 coincides with a common-pole configuration r=h/A.
   This is an additional check. No modification of the archived library. -/
namespace BLP.Params.R04
noncomputable section
def sample : BLP.Params where
  h := 1/2
  g := 1/2
  r := 1/3
  b := 1/2
  k := 3/16
  v := 1
  p := 5/2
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
  hp := by norm_num
  hy := by norm_num

theorem double_factor (z : ℂ) :
    sample.F z = (z-2)^2 * ((3*z-1)*(16*z^2-9*z+2)/96) ∧
    ((3*(2:ℂ)-1)*(16*2^2-9*2+2)/96) = 5/2 := by
  constructor
  · norm_num [F, sample, D, A, B]
    ring
  · norm_num

theorem double_test :
    sample.GTP ∧ sample.Strict ∧ sample.r = sample.h / sample.A ∧
    sample.F 2 = 0 ∧ sample.dF 2 2 = 0 ∧
    sample.row 2 3 * sample.drow 2 2 4 - sample.row 2 4 * sample.drow 2 2 3 = -25/12 := by
  have hg : sample.GTP := by norm_num [sample, GTP]
  have hs : sample.Strict := sample.product_strict hg (by norm_num [prodLag,sample])
  refine ⟨hg,hs,?_,?_,?_,?_⟩
  · norm_num [sample,A]
  · rw [(double_factor 2).1]
    norm_num
  · norm_num [dF,dL,L,A,D,B,sample]
  · rw [jump_minor]
    norm_num [A,D,H,L,dL,dH,sample]
/-- The spurious minor obtained by repeating the same row instead of taking a derivative. -/
theorem repeated_row :
    sample.row 2 3 * sample.row 2 4 - sample.row 2 4 * sample.row 2 3 = 0 := by
  ring
end
end BLP.Params.R04
#print axioms BLP.Params.R04.double_factor
#print axioms BLP.Params.R04.double_test
#print axioms BLP.Params.R04.repeated_row
