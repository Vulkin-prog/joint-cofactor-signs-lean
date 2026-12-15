module

public import JointCofactors.BasisData
public import JointCofactors.Signed

/-! # Removing a logarithmic weight on every partial cell -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


variable {G : Type} [CommGroup G]
  {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {a : G} {x y M s : ℝ}

omit [CommGroup G] in
theorem test_bound (a b : G) (x y t : ℝ) : |test a b x y t| ≤ if t≤y then 1 else 0 := by
  unfold test
  by_cases h : t≤y <;> simp [h]
  split <;> simp

theorem cell_le_one (hr : admissible P r) (z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    |cell P r z w a x y| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (cdf_range hr z y).2
  apply sum_le_sum
  intro S hS
  rw [abs_mul,atom_abs hr (by norm_num) hS]
  exact mul_le_mul_of_nonneg_left (test_bound _ _ _ _ _) (atom_nn hr hS)

theorem cell_deriv (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    HasDerivWithinAt (cellHinge P r z w a x) (cell P r z w a x y) (Set.Ici y) y := by
  have h := HasDerivWithinAt.fun_sum (u:=P.powerset) (fun S _ =>
    (kink (loc z S) y).const_mul (if x<loc z S ∧ label w S=a then atom P r (-1) S else 0))
  convert h using 1
  · rfl
  unfold cell
  apply sum_congr rfl
  intro S _
  unfold test
  by_cases h₁ : x < loc z S <;> by_cases h₂ : label w S=a <;>
    by_cases h₃ : loc z S≤y <;> simp [h₁,h₂,h₃]

theorem cell_formula (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    y*cell P r z w a x y = markedCell P r z w a x y + cellHinge P r z w a x y := by
  rw [cell,markedCell,cellHinge,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  unfold test
  by_cases h : loc z S≤y
  · rw [max_eq_left (sub_nonneg.mpr h)]
    simp only [h,true_and]
    split <;> ring
  rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
  simp [h]

theorem cell_zero (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x : ℝ) :
    cellHinge P r z w a x x=0 := by
  apply sum_eq_zero
  intro S _
  split
  next h => simp [max_eq_right (sub_nonpos.mpr h.1.le)]
  simp

/-- A uniform estimate of the marked law on prefixes of a cell loses
only the reciprocal of the left endpoint. -/
theorem unweight_cell (hx : 0<x) (hy : x≤y)
    (hm : ∀ t : ℝ,x≤t → t≤y → |markedCell P r z w a x t| ≤ M) :
    |cell P r z w a x y| ≤ M/x := by
  have hp := hx.trans_le hy
  have hb (s : ℝ) (hs : |s|=1) : s*cell P r z w a x y ≤ M/x := by
    let F (t : ℝ) := s*cellHinge P r z w a x t+M
    have hc : Continuous F := by unfold F cellHinge;fun_prop
    have hd (t : ℝ) (_h : t∈Set.Ico x y) :
        HasDerivWithinAt F (s*cell P r z w a x t) (Set.Ici t) t :=
      ((cell_deriv P r z w a x t).const_mul s).add_const M
    have hi (t : ℝ) (h : t∈Set.Icc x y) : t*(s*cell P r z w a x t) ≤ F t := by
      have hh := le_abs_self (s*markedCell P r z w a x t)
      rw [abs_mul,hs,one_mul] at hh
      rw [mul_left_comm,cell_formula]
      dsimp [F];linarith [hm t h.1 h.2]
    have he := power_bound hy (show 0<x+0 by linarith) hc.continuousOn hd
      (u:=1) (fun t h => by simpa using hi t ⟨h.1,h.2.le⟩)
    rw [add_zero,add_zero,rpow_one,rpow_one,show F x=M by simp [F,cell_zero]] at he
    exact (le_div_iff₀' hp).mpr (hi y ⟨hy,le_rfl⟩) |>.trans he
  exact abs_le.mpr ⟨by linarith [hb (-1) (by norm_num)],by simpa using hb 1 (by norm_num)⟩

end
end JointCofactors
end
