module

public import JointCofactors.Messages

/-! # Uniform stability for a rank-one dependence profile -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {α β γ : Type} {W : Finset α} {M : Finset β} {K : Finset γ}
  {m : α → β → ℝ} {v : α → ℝ}

theorem report_contract (hm : reports W M m) (v : α → ℝ) :
    (∑ b∈M,|reported W m v b|)≤∑ w∈W,|v w| := by
  rw [←total_score hm (fun w => |v w|)]
  apply sum_le_sum
  intro b hb
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro w hw
  rw [abs_mul,abs_of_nonneg (hm.1 w hw b hb)]

theorem column_stability (hm : reports W M m) (u v : α → ℝ) (d : ℝ) :
    |(∑ b∈M,|reported W m u b|) - (∑ b∈M,|reported W m v b|)*(|d|)| ≤
      ∑ w∈W, |u w - v w*d| := by
  rw [sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (report_contract hm (fun w => u w-v w*d))
  apply sum_le_sum
  intro b _
  rw [←abs_mul]
  apply (abs_abs_sub_abs_le _ _).trans
  simp only [reported,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
  exact le_rfl

/-- A rank-one approximation of the joint discrepancy matrix passes
through every stochastic disclosure with no growth of the absolute
error. Multiplication by one half recovers the total variation scale. -/
theorem rank_one (hm : reports W M m) (K : Finset γ) (D : γ → α → ℝ)
    (v : α → ℝ) (f : γ → ℝ) :
    |(∑ j∈K,∑ b∈M,|reported W m (D j) b|) -
      (∑ b∈M, |reported W m v b|)*(∑ j∈K,|f j|)| ≤
        ∑ j∈K,∑ w∈W,|D j w-v w*f j| := by
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun _ _ => column_stability hm _ _ _

theorem one_bit_approximation (W : Finset α) (K : Finset γ) (D : γ → α → ℝ)
    (v : α → ℝ) (f : γ → ℝ) :
    |(∑ j∈K,∑ b : Bool,|reported W (oneBit v) (D j) b|) -
      (∑ w∈W,|v w|)*(∑ j∈K,|f j|)| ≤
        ∑ j∈K,∑ w∈W,|D j w-v w*f j| := by
  rw [←one_bit W v]
  exact rank_one (bit_reports W v) K D v f

end
end JointCofactors
end
