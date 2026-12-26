import BLP.CircleDefs
import BLP.Count
namespace BLP.Params
noncomputable section
variable (m : Params)
def inside : ℕ := (m.transition.charpoly.roots.filter (fun z => ‖z‖ < 1)).card
def outside : ℕ := (m.transition.charpoly.roots.filter (fun z => 1 < ‖z‖)).card
def Strict : Prop := m.Clear ∧ m.inside = 3
end
end BLP.Params
