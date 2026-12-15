module

public import JointCofactors.BasisData
public import JointCofactors.Levels

/-! # Admissibility of the shrinking lower endpoint -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem scale_ratio (h : 0<B) : cutoff B / (theta B/4) = 4/B^((2:ℝ)/5) := by
  unfold cutoff theta
  rw [sqrt_eq_rpow]
  field_simp
  rw [←rpow_add h,←rpow_add h]
  norm_num

theorem scales :
    ∀ᶠ B : ℝ in atTop, 1≤B ∧ 10≤log (B^1000) ∧ 4*log (B^1000)≤√B ∧
    1000*cutoff B≤theta B := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1/4000),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually (eventually_ge_atTop 1000)]
    with B hB hL ha hb
  have h : 0<B := by linarith
  rw [log_pow]
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg h.le _)] at ha
  have hp : 0<theta B := by unfold theta;positivity
  refine ⟨hB,by norm_num;linarith,?_,?_⟩
  · rw [sqrt_eq_rpow]
    norm_num
    linarith [le_abs_self (log B)]
  · have hk : cutoff B / (theta B/4) ≤ 4/1000 := by
      rw [scale_ratio h]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
    rw [div_le_iff₀ (by positivity)] at hk
    linarith

theorem geometric (h : 0<B) :
    (cutoff B / (theta B/4))^250 = 4^250/B^100 := by
  rw [scale_ratio h,div_pow,←rpow_mul_natCast h.le,←rpow_natCast B 100]
  norm_num

end
end JointCofactors
end
