module

public import JointCofactors.BasisData
public import JointCofactors.Scale

/-! # The explicit constant and the residual term -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem principal (hB : 0<B) (hL : 0<log (B^1000)) (d : ℕ) (δ : ℝ) :
    density d*(36*(budget B)^((1:ℝ)/2)/(theta B/4)^((1:ℝ)/4)*δ)/(theta B/4)
      = localConstant*(δ/d.totient)/(R B)^((1:ℝ)/2)/(theta B)^((5:ℝ)/4) := by
  have hθ : 0<theta B := by unfold theta; positivity
  have hr : budget B = 2/(R B) := by unfold budget R; field_simp
  have hp : 0<R B := by unfold R; positivity
  rw [hr,div_rpow (by norm_num) hp.le,div_rpow hθ.le (by norm_num)]
  unfold localConstant density
  rw [show (5:ℝ)/4=1/4+1 by norm_num,rpow_add_one (by norm_num : (4:ℝ) ≠ 0),
    rpow_add_one hθ.ne']
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem negligible (hB : 1≤B) (hC : 40+4^250 ≤ B) :
    (8*(1/B^1000)+2*(1/B^100))/(theta B/4) + (cutoff B/(theta B/4))^250 ≤ 1/B^80 := by
  have hp : 0<B := by linarith
  have h₀ : 0<theta B := by unfold theta;positivity
  have hl : 1/B ≤ theta B := by
    apply one_div_le_one_div_of_le (by positivity : 0<B^((1:ℝ)/10))
    simpa using rpow_le_rpow_of_exponent_le hB (by norm_num : (1:ℝ)/10≤1)
  have he : 1/B^1000 ≤ 1/B^100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB (by decide))
  rw [geometric hp]
  calc
    _ ≤ (8*(1/B^100)+2*(1/B^100))/(1/B/4) + 4^250/B^100 := by gcongr
    _ ≤ (40+4^250)/B^99 := by
      field_simp
      linarith
    _ ≤ B^19/B^99 := div_le_div_of_nonneg_right
      (hC.trans (le_self_pow₀ hB (by decide))) (by positivity)
    _ = _ := by field_simp

theorem allowance_price (hB : 1≤B) (hC : 40+4^250 ≤ B)
    (hL : 0<log (B^1000)) (d : ℕ) (δ : ℝ) :
    price (budget B) (theta B/4) δ (1/B^1000) (1/B^100) (density d)/(theta B/4)
    + (cutoff B/(theta B/4))^250 ≤ allowance B δ d := by
  unfold price allowance
  rw [add_div,principal (by linarith) hL]
  linarith [negligible hB hC]

end
end JointCofactors
end
