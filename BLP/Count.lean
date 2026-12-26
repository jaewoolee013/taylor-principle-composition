import BLP.Model
import BLP.Exterior
import BLP.Partner

/-!
# Multiplicity-aware count for the transition matrix

The secant polynomial gives the quotient by the first linear factor. Even
when the partner is the same point, membership in the quotient's root
multiset gives one more occurrence in the characteristic polynomial.
-/

namespace BLP.Params
noncomputable section
open Polynomial
variable (m : BLP.Params)

private def secantPoly (z : ℂ) : ℂ[X] :=
  (((X-C (m.h : ℂ))*(X-C (m.r : ℂ))+C (z-1)*(X-C (m.r : ℂ))+
      C ((z-1)*(z-m.h))-C (m.D : ℂ)*(X+C z)) *
    (X-C (m.g : ℂ))*(C (m.b : ℂ)*X-1) +
    C (m.L z)*(C (m.b : ℂ)*X-1+C ((z-m.g)*m.b)) -
    C (m.k : ℂ)*((X+C z)*(X-C (m.B : ℂ))*(C (m.A : ℂ)*X-C (m.h : ℂ)) +
      C (z^2)*(C (m.A : ℂ)*X-C (m.h : ℂ)) + C (z^2*(z-m.B)*m.A))) * C (m.b : ℂ)⁻¹

private theorem secantPoly_eval (z w : ℂ) :
    (m.secantPoly z).eval w = m.dF z w / m.b := by
  simp only [secantPoly, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    dF, dL, div_eq_mul_inv]

private theorem charpoly_factor (z : ℂ) (hz : m.F z = 0) :
    m.transition.charpoly = (X-C z)*m.secantPoly z := by
  apply Polynomial.funext
  intro w
  rw [transition_charpoly, eval_mul, eval_sub, eval_X, eval_C, secantPoly_eval,
    ← mul_div_assoc, secant_F, hz, sub_zero]

theorem exterior_card (h : m.GTP) :
    2 ≤ (m.transition.charpoly.roots.filter (fun z => 1 < ‖z‖)).card := by
  obtain ⟨z, hz, hf⟩ := m.exterior h
  obtain ⟨w, hw, _, hd, _⟩ := m.partner h z hz hf
  have hn : m.transition.charpoly ≠ 0 := by
    intro he
    have hu := m.transition_charpoly 1
    rw [he, eval_zero, F_at_one] at hu
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr (m.q0_pos h).ne')
      (Complex.ofReal_ne_zero.mpr m.hb.ne')) hu.symm
  rw [m.charpoly_factor z hf] at hn ⊢
  have hq : m.secantPoly z ≠ 0 := right_ne_zero_of_mul hn
  have hmem : w ∈ (m.secantPoly z).roots := by
    rw [mem_roots hq, IsRoot.def, secantPoly_eval, hd, zero_div]
  rw [roots_mul hn, roots_X_sub_C, Multiset.filter_add, Multiset.card_add]
  have h₁ : 0 < (({z} : Multiset ℂ).filter (fun u => 1 < ‖u‖)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨by simp, hz⟩⟩
  have h₂ : 0 < ((m.secantPoly z).roots.filter (fun u => 1 < ‖u‖)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨w, Multiset.mem_filter.mpr ⟨hmem, hw⟩⟩
  omega

/-- The upper bound still holds if every root *on* the circle is included. -/
theorem closed_disk_card (h : m.GTP) :
    (m.transition.charpoly.roots.filter (fun z => ‖z‖ ≤ 1)).card ≤ 3 := by
  have hc := Polynomial.card_roots' m.transition.charpoly
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Multiset.filter_add_not (fun z : ℂ => 1 < ‖z‖) m.transition.charpoly.roots,
    Multiset.card_add] at hc
  simp only [not_lt] at hc
  have he := m.exterior_card h
  omega

end
end BLP.Params
