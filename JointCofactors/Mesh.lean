module

public import JointCofactors.PrimeCosts

/-! # The signed estimate at every admissible scale -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem mesh_loss (hB : 1≤B) (hL : 0<log (B^1000)) (ht : log (B^1000) ≤ √B) :
    B^((1:ℝ)/40) ≤ (R B)^((1:ℝ)/2) * (theta B)^((5:ℝ)/4) := by
  have hp : 0<B := by linarith
  have h₀ : √B ≤ R B := by
    rw [R,le_div_iff₀ hL]
    exact (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rpow_le_rpow (sqrt_nonneg _) h₀
    (by norm_num : (0:ℝ)≤1/2)) (by unfold theta; positivity))
  rw [sqrt_eq_rpow,←rpow_mul hp.le,theta,one_div (B^((1:ℝ)/10)),inv_rpow (by positivity),
    ←rpow_mul hp.le,←div_eq_mul_inv,←rpow_sub hp]
  exact rpow_le_rpow_of_exponent_le hB (by norm_num)

theorem residual (hB : 1≤B) {μ : ℝ} (hμ : 1/B^3 ≤ μ) : 1/B^80 ≤ μ * decay B := by
  have hp : 0<B := by linarith
  apply le_trans _ (mul_le_mul hμ (decay_range hB).1 (by positivity) (by linarith [show 0<1/B^3 by positivity]))
  rw [div_mul_div_comm,one_mul,←pow_succ]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB (by decide))

theorem mesh_allowance (hB : 1≤B) (hL : 0<log (B^1000)) (ht : log (B^1000) ≤ √B)
    (hμ : 1/B^3 ≤ δ/d.totient) :
    allowance B δ d ≤ (localConstant+1)*(δ/d.totient)*decay B := by
  have hp : 0<B := by linarith
  have hμ' : 0≤δ/d.totient := le_trans (by positivity) hμ
  rw [allowance,div_div]
  have hc : 0≤localConstant := by unfold localConstant;positivity
  have hm := div_le_div_of_nonneg_left (mul_nonneg hc hμ') (by positivity) (mesh_loss hB hL ht)
  have h₀ := residual hB hμ
  rw [decay] at h₀ ⊢
  exact (add_le_add hm h₀).trans_eq (by ring)

end
end JointCofactors
end
