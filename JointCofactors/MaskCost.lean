module

public import JointCofactors.Extraction

/-! # The cost of bounded affine masks -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


theorem mask_cubic (s t u v : ℂ) (hs : ‖s‖+‖t‖≤1) (hu : ‖u‖+‖v‖≤1) :
    ‖t*v*(s+u)‖ ≤ 8/27 := by
  let z := (‖s‖+‖u‖)/2
  have hz : 0≤z := by unfold z;positivity
  have hz' : z≤1 := by unfold z;linarith [norm_nonneg t,norm_nonneg v]
  have he : ‖t‖*‖v‖≤(1-z)^2 := by
    have ht : ‖t‖+‖v‖≤2*(1-z) := by unfold z;linarith
    nlinarith [sq_nonneg (‖t‖-‖v‖),norm_nonneg t,norm_nonneg v]
  rw [norm_mul,norm_mul]
  apply (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (sq_nonneg _)).trans
  rw [show ‖s‖+‖u‖=2*z by unfold z;ring]
  linarith [mul_nonneg (sq_nonneg (z-1/3)) (show 0≤4/3-z by linarith)]

/-- Any common interpolation using affine masks bounded on the unit
disc must reproduce the third-degree profiles in both orders. These
two constraints alone imply the lower bound. -/
theorem mask_minimum {ι : Type} (I : Finset ι) (c s t u v : ι → ℂ)
    (hs : ∀ i∈I, ‖s i‖+‖t i‖≤1) (hu : ∀ i∈I, ‖u i‖+‖v i‖≤1)
    (hx : ∑ i∈I,c i*t i*v i*s i=1) (hy : ∑ i∈I,c i*t i*v i*u i=1) :
    27/4 ≤ ∑ i∈I,‖c i‖ := by
  have hh : (∑ i∈I,c i*(t i*v i*(s i+u i)))=2 := by
    simp only [mul_add,sum_add_distrib,←mul_assoc,hx,hy,one_add_one_eq_two]
  have ht : ‖(2:ℂ)‖ ≤ (∑ i∈I,‖c i‖)*(8/27) := by
    rw [←hh,sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mask_cubic _ _ _ _ (hs i hi) (hu i hi)) (norm_nonneg _)
  norm_num at ht
  linarith

end
end JointCofactors
end
