import BLP.Band
import BLP.Frontier
namespace BLP.Params
noncomputable section
set_option maxHeartbeats 1400000
def ruleA : Params where
  h := 99/100
  g := 199/200
  r := 249/250
  b := 9/10
  k := 109/4851000
  v := 6
  p := 2141/2180
  y := 1/10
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
def ruleB := ruleA.policyAt (362/545) (1/5) (by norm_num) (by norm_num)

theorem paired_rules :
    ruleA.k = (1-(99/100)*ruleA.b)*(1-99/100)/((99/100)*(1+8*ruleA.v)) ∧
    ruleA.response = 13/10 ∧ ruleB.response = 13/10 ∧
    (ruleA.inside = 1 ∧ ruleA.onCircle = 0 ∧ ruleA.outside = 4) ∧
    (ruleB.inside = 3 ∧ ruleB.onCircle = 0 ∧ ruleB.outside = 2) := by
  have hg : ruleB.GTP := by norm_num [GTP, ruleB, policyAt, ruleA]
  have hh : ruleA.GTP := by norm_num [GTP, ruleA]
  have hb : ruleA.b < ruleA.prodLag := by norm_num [ruleA, prodLag]
  have hs : ruleB.Strict := by
    apply ruleB.strict_above hg hb (v:=13/50000) (by norm_num)
    all_goals norm_num [J,K,C2,q0,cD,cK,D,B,A,S,T,prodLag,pairs,ruleB,policyAt,ruleA]
  refine ⟨?_,?_,?_,?_,(ruleB.strict_iff.mp hs).1,ruleB.clear_iff_count.mp hs.1,
      (ruleB.strict_iff.mp hs).2⟩
  · norm_num [ruleA]
  · norm_num [response,ruleA]
  · norm_num [response,ruleB,policyAt,ruleA]
  · apply ruleA.explosive_below hh hb (v:=13/50000) (by norm_num) (by norm_num)
    all_goals norm_num [J,K,C2,q0,cD,cK,D,B,A,S,T,prodLag,pairs,ruleA]
end
end BLP.Params
