module

public import JointCofactors.BasisData

/-! # Abel summation on a moving logarithmic interval -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

open MeasureTheory

theorem inv_sq_int (h : 0<X) (Y : ℝ) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc X Y) := by
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc X Y) := by
    intro t ht
    have hp := h.trans_le ht.1
    exact (show ContinuousAt (fun s : ℝ => (s^2)⁻¹) t by fun_prop (disch:=positivity)).continuousWithinAt
  exact hc.integrableOn_Icc

theorem abel (f : ℕ → ℝ) (h : 0<X) (h' : X≤Y) :
    segment f X Y = Y⁻¹*partialSum f Y - X⁻¹*partialSum f X +
      ∫ t in Set.Ioc X Y,(t^2)⁻¹*partialSum f t := by
  have ed : deriv (fun x : ℝ => x⁻¹) = fun x => -((x^2)⁻¹) := by
    ext x
    simp [deriv_inv]
  have hi : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc X Y) := by
    rw [ed]
    exact (inv_sq_int h Y).neg
  have hd (t : ℝ) (ht : t∈Set.Icc X Y) : DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t :=
    differentiableAt_inv (h.trans_le ht.1).ne'
  unfold segment partialSum
  rw [sum_mul_eq_sub_sub_integral_mul f h.le h' hd hi,ed]
  simp only [neg_mul,integral_neg,sub_neg_eq_add]

theorem inv_int (h : 0<X) (Y : ℝ) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc X Y) := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc X Y) :=
    continuousOn_id.inv₀ fun _ ht => (h.trans_le ht.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

end
end JointCofactors
end
