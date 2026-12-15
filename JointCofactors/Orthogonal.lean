module

public import JointCofactors.LargeShift
public import Mathlib.Algebra.Order.Chebyshev

/-! # Removing the need for a limiting residue profile -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


/-- If every normalized divisor weight lowers a real correlation by at
least δ per site, the sum of the centered cross moments is quadratic
in the number of weights. Disjoint prime bands have only linear total
second moment in the limit at fixed bands. -/
theorem band_transfer {α ι : Type} (W : Finset α) (I : Finset ι)
    (F : α → ℝ) (D : ι → α → ℝ) {δ : ℝ} (hd : 0≤δ)
    (hw : W.Nonempty) (hf : ∀ w∈W, |F w|≤1)
    (h : ∀ i∈I,δ*W.card ≤ (∑ w∈W,F w) - (∑ w∈W,F w*D i w)) :
    δ^2*W.card*I.card^2 ≤ ∑ i∈I,∑ j∈I,∑ w∈W,(1-D i w)*(1-D j w) := by
  let Z (w : α) := ∑ i∈I,(1-D i w)
  have h₁ : I.card*(δ*W.card) ≤ ∑ w∈W,F w*Z w := by
    have hh := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at hh
    apply hh.trans_eq
    simp only [Z,mul_sum]
    rw [sum_comm (s:=W)]
    simp only [mul_sub,mul_one,sum_sub_distrib]
  have h₂ : (∑ w∈W,F w^2) ≤ W.card := by
    simpa using (sum_le_sum fun w (h' : w∈W) =>
      show F w^2 ≤ (1:ℝ) by simpa using (sq_le_sq.mpr ((hf w h').trans (le_abs_self _))))
  have hh := (pow_le_pow_left₀ (by positivity) h₁ 2).trans ((sum_mul_sq_le_sq_mul_sq W F Z).trans
    (mul_le_mul_of_nonneg_right h₂ (sum_nonneg fun _ _ => sq_nonneg _)))
  have he : ∑ w∈W,Z w^2=∑ i∈I,∑ j∈I,∑ w∈W,(1-D i w)*(1-D j w) := by
    simp only [Z,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [mul_comm]
  rw [←he]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hw) : (0:ℝ)<W.card)
  linarith

end
end JointCofactors
end
