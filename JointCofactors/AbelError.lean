module

public import JointCofactors.Abel

/-! # Uniform errors for a whole logarithmic band -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

open MeasureTheory

theorem inverse_error (ht : 0<t) (hh : |A-t*c|≤E*t) : |t⁻¹*A-c|≤E := by
  have hx : t⁻¹*A-c=(A-t*c)/t := by field_simp
  rw [hx,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact hh

theorem abel_error (f : ℕ → ℝ) (h : 0<X) (h' : X≤Y)
    (ha : ∀ t ∈ Set.Icc X Y, |partialSum f t-t*c|≤E*t) :
    |segment f X Y - c*(log Y-log X)| ≤ E*(2+log Y-log X) := by
  have hY := h.trans_le h'
  have hv := inv_int h Y
  have hi : (∫ t in Set.Ioc X Y,t⁻¹)=log Y-log X := by
    rw [←intervalIntegral.integral_of_le h',integral_inv,log_div hY.ne' h.ne']
    rw [Set.uIcc_of_le h']
    exact fun hh => h.not_ge hh.1
  have hb : |(∫ t in Set.Ioc X Y,(t^2)⁻¹*partialSum f t) -c*(log Y-log X)| ≤
      E*(log Y-log X) := by
    have hI : IntegrableOn (fun t => (t^2)⁻¹*partialSum f t) (Set.Ioc X Y) :=
      (integrableOn_mul_sum_Icc f (m:=0) h.le (inv_sq_int h Y)).mono_set Set.Ioc_subset_Icc_self
    rw [←hi,←integral_const_mul,←integral_const_mul,←integral_sub hI
      (hv.const_mul c),← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hv.const_mul E)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := h.trans ht.1
    rw [Real.norm_eq_abs,show (t^2)⁻¹*partialSum f t-c*t⁻¹ =
      (t⁻¹*partialSum f t-c)*t⁻¹ by ring,abs_mul,abs_of_pos (inv_pos.mpr ht')]
    exact mul_le_mul_of_nonneg_right (inverse_error ht' (ha t ⟨ht.1.le,ht.2⟩)) (by positivity)
  have hX' := inverse_error h (ha X ⟨le_rfl,h'⟩)
  have hY' := inverse_error hY (ha Y ⟨h',le_rfl⟩)
  rw [abel f h h',abs_le]
  rw [abs_le] at hb hX' hY'
  constructor <;> linarith

end
end JointCofactors
end
