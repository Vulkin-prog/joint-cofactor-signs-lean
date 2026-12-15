module

public import JointCofactors.Primitive

/-! # A reverse differential inequality for the unsigned lower tail -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {P : Finset ℕ} {r z : ℕ → ℝ} {s x D : ℝ}

theorem positive_hinge (hu : uniform P r z D) (hx : 0 ≤ x) (ht : x ≤ 4) :
    hinge P r z 1 x ≤ (x+D)^((5:ℝ)/4) := by
  have hd := hu.2.2.1
  have he (u : ℝ) (h : u ∈ Set.Ico x 4) :
      (u+D)*(-cdf P r z 1 u) ≤ (5/4)*(-hinge P r z 1 u) := by
    have hr := renewal hu (s:=1) (abs_one) (hx.trans h.1) h.2.le
    linarith [(abs_le.mp hr).1]
  have hp := power_bound ht (by linarith : 0 < x+D)
    (smooth_hinge P r z 1).neg.continuousOn (fun u _ => (derivative P r z 1 u).neg) he
  have h₄ : hinge P r z 1 4 ≤ 4 := by
    apply (le_abs_self _).trans
    apply (hinge_bound hu.1 hu.2.1 abs_one (by norm_num : (0:ℝ) ≤ 4)).trans
    exact mul_le_of_le_one_right (by norm_num) (cdf_range hu.1 z 4).2
  have hi : (4:ℝ) ≤ (4+D)^((5:ℝ)/4) :=
    (le_add_of_nonneg_right hd.le).trans (Real.self_le_rpow_of_one_le (by linarith) (by norm_num))
  have hj : -1 ≤ -hinge P r z 1 4/(4+D)^((5:ℝ)/4) := by
    rw [le_div_iff₀ (by positivity)];linarith
  have hq := hj.trans hp
  rw [le_div_iff₀ (by positivity),Pi.neg_apply] at hq
  linarith

theorem lower_hinge (hr : admissible P r) (z : ℕ → ℝ) (x : ℝ) :
    x*cdf P r z 1 x ≤ hinge P r z 1 (2*x) := by
  rw [cdf,hinge,mul_sum]
  apply sum_le_sum
  intro S h
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr h)
  split
  next h => exact (show x*1≤2*x-loc z S by linarith).trans (le_max_left _ _)
  simp

/-- Uniform small-product estimate from the marked intensity alone. -/
theorem lower_tail (hu : uniform P r z D) (hx : D ≤ x) :
    cdf P r z 1 x ≤ 9*x^((1:ℝ)/4) := by
  have hd := hu.2.2.1
  have hp : 0<x := hd.trans_le hx
  by_cases h : 2*x ≤ 4
  · have he := (lower_hinge hu.1 z x).trans (positive_hinge hu (by positivity) h)
    have hi := he.trans (Real.rpow_le_rpow (by positivity) (show 2*x+D≤3*x by linarith)
      (by norm_num))
    apply le_of_mul_le_mul_left _ hp
    apply hi.trans
    rw [Real.mul_rpow (by norm_num) hp.le]
    have ht : (3:ℝ)^((5:ℝ)/4)≤9 := by
      convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (by norm_num :
        (5:ℝ)/4≤2) using 1
      norm_num
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^((5:ℝ)/4))).trans_eq
    rw [show (5:ℝ)/4=1+1/4 by norm_num, Real.rpow_add hp,rpow_one];ring
  have hh := Real.one_le_rpow (by linarith : 1≤x) (by norm_num : (0:ℝ) ≤ 1/4)
  linarith [(cdf_range hu.1 z x).2]

end
end JointCofactors
end
