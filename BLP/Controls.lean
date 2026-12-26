import BLP.Main
import BLP.Results
/-! Admissible tests for a confluent pair, a Taylor equality and a
determinacy case outside an ordering of the discount and lag coefficients. -/
namespace BLP.Params
noncomputable section

def confluent : Params where
  h := 1/2
  g := 1/2
  r := 1/2
  b := 1/2
  k := 27/160
  v := 1
  p := 3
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
  hy := le_rfl

theorem confluent_check :
    confluent.GTP ∧ confluent.F 2 = 0 ∧ confluent.dF 2 2 = 0 ∧
    confluent.Strict ∧ confluent.JumpUnique := by
  have h : confluent.GTP := by norm_num [GTP,confluent]
  have he : confluent.F 2 = 0 := by norm_num [F,D,A,B,confluent]
  have hd : confluent.dF 2 2 = 0 := by norm_num [dF,L,dL,D,A,B,confluent]
  have hz : 1 < ‖(2:ℂ)‖ := by norm_num
  exact ⟨h,he,hd,confluent.product_strict h (by norm_num [prodLag,confluent]),
    confluent.unique_of_pair 2 2 hz hz he hd (Or.inr ⟨2,2,by norm_num,by norm_num,by norm_num,by norm_num⟩)⟩

theorem equality_check :
    let a := confluent.policyAt 1 0 zero_le_one le_rfl
    ¬a.GTP ∧ a.F 1 = 0 ∧ ¬a.Strict := by
  let a := confluent.policyAt 1 0 zero_le_one le_rfl
  have h : ¬a.GTP := by norm_num [a,GTP,policyAt]
  exact ⟨h,by norm_num [a,F,D,A,B,policyAt],fun hs => h (a.necessary hs)⟩

theorem product_gain :
    let a : Params := { confluent with b := 1/4, hb := by norm_num, hB := by norm_num }
    a.b < a.h ∧ a.b < a.g ∧ a.b < a.r ∧ a.GTP ∧ a.Strict := by
  let a : Params := { confluent with b := 1/4, hb := by norm_num, hB := by norm_num }
  have h : a.GTP := by norm_num [a,confluent,GTP]
  refine ⟨?_,?_,?_,h,a.product_strict h ?_⟩ <;> norm_num [a,confluent,prodLag]

end
end BLP.Params
