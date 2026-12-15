module

public import JointCofactors.BasisData
public import JointCofactors.Repeated

/-! # Simultaneous signed and positive renewal inequalities -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


variable {P S : Finset ℕ} {r z : ℕ → ℝ} {s x ε D : ℝ}

theorem prefix_shift (hr : admissible P r) (hs : |s|=1) (hz : ∀ p ∈ P,0 ≤ z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε) (x : ℝ) :
    |x*cdf P r z s x-hinge P r z s x -
      s*(∑ S ∈ P.powerset,atom P r s S*weight P r z (x-loc z S))| ≤
        2*ε*x*cdf P r z 1 x := by
  let f (S : Finset ℕ) : ℝ := if loc z S ≤ x then 1 else 0
  let g (p : ℕ) (S : Finset ℕ) : ℝ := if z p ≤ x-loc z S then 1 else 0
  have hi (p) (_ : p∈P) (S) (_ : S∈P.powerset) (h : p∉S) : f (insert p S)=g p S := by
    simp only [f,g,loc,sum_insert h,le_sub_iff_add_le]
  have hf (S) (_ : S∈P.powerset) : |f S| ≤ if loc z S ≤ x then 1 else 0 := by
    unfold f;split <;> simp
  have hg (p) (hp : p∈P) (S) (_ : S∈P.powerset) :
      |g p S| ≤ if loc z S ≤ x then 1 else 0 := by
    unfold g;split_ifs <;> simp_all only [abs_one,abs_zero] <;> linarith [hz p hp]
  have h : x*cdf P r z s x-hinge P r z s x=
      ∑ S ∈ P.powerset,atom P r s S*(loc z S*f S) := by
    rw [cdf,hinge,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro S hS
    unfold f
    split
    next h => rw [max_eq_left (sub_nonneg.mpr h)];ring
    next h => rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le)];ring
  rw [h]
  exact repeat_bound hr hs hz he hε hi hf hg

/-- Signed renewal has coefficient three quarters. In the positive law
it is five quarters, giving the small-product estimate in reverse. -/
theorem renewal (hu : uniform P r z D) (hs : |s|=1) (_hx : 0 ≤ x) (hx' : x ≤ 4) :
    |x*cdf P r z s x-(1+s/4)*hinge P r z s x| ≤ D*cdf P r z 1 x := by
  obtain ⟨hr,hz,hd,ε,hε,he,hw⟩ := hu
  have h₁ := prefix_shift hr hs hz he hε x
  have h₂ : |(∑ S ∈ P.powerset,atom P r s S*weight P r z (x-loc z S)) -
      (∑ S ∈ P.powerset,atom P r s S*(max (x-loc z S) 0/4))| ≤
        (D-8*ε)*cdf P r z 1 x := by
    apply shift_estimate hr hs
    intro S hS
    split
    next h =>
      rw [max_eq_left (sub_nonneg.mpr h),mul_one]
      linarith [hw (x-loc z S) (by linarith) (by linarith [loc_nn hz hS])]
    next h =>
      have ha : weight P r z (x-loc z S)=0 := by
        apply sum_eq_zero
        intro p hp
        rw [ite_eq_right (by linarith [hz p hp] : ¬ z p ≤ x-loc z S),mul_zero]
      simp [ha,max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
  simp_rw [←mul_div_assoc] at h₂
  rw [←sum_div] at h₂
  change |_ - hinge P r z s x/4| ≤ _ at h₂
  let A := ∑ S ∈ P.powerset,atom P r s S*weight P r z (x-loc z S)
  rw [show x*cdf P r z s x-(1+s/4)*hinge P r z s x =
    (x*cdf P r z s x-hinge P r z s x-s*A) + s*(A-hinge P r z s x/4) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul s,hs,one_mul]
  apply (add_le_add h₁ h₂).trans
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hε) (cdf_range hr z x).1]

end
end JointCofactors
end
