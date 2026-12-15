module

public import JointCofactors.BasisData
public import JointCofactors.Translate

/-! # From a prime estimate in unit classes to a finite difference of primitives -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

omit [CommGroup G] in
theorem balanced_cell (hb : balanced Q r z w η c E) (a : G) (hxy : x≤y) (hy : y≤4) :
    |primeCell Q r z w a x y - c*(max (y-η) 0-max (x-η) 0)| ≤ 2*E := by
  have he : primeCell Q r z w a x y =
      (∑ p ∈ Q,z p*r p*(if z p≤y ∧ w p=a then 1 else 0)) -
       ∑ p ∈ Q,z p*r p*(if z p≤x ∧ w p=a then 1 else 0) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold test
    split_ifs <;> first | ring1 | grind
  rw [he,abs_le]
  have h₁ := abs_le.mp (hb a y hy)
  have h₂ := abs_le.mp (hb a x (hxy.trans hy))
  constructor <;> linarith

theorem prime_kernel (hr : admissible P r) (hz : ∀ p ∈ P,0 ≤ z p)
    (hb : balanced Q r z w η c E) (a : G) (hxy : x≤y) (hy : y≤4) :
    |(∑ p ∈ Q,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)) -
      c*(hinge P r z (-1) (y-η)-hinge P r z (-1) (x-η))| ≤ 2*E := by
  rw [translates,hinge,hinge,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [←one_mul (2*E),←atom_total P r,sum_mul]
  apply sum_le_sum
  intro S hS
  rw [←mul_sub,mul_left_comm c,←mul_sub,abs_mul,atom_abs hr (by norm_num) hS]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hS)
  rw [sub_right_comm y η,sub_right_comm x η]
  exact balanced_cell hb _ (sub_le_sub_right hxy _) (by linarith [loc_nn hz hS])

theorem difference (hu : uniform P r z D) (ht : D≤t) (hx : t≤x) (hxy : x≤y) (hy : y≤4) :
    |hinge P r z (-1) y-hinge P r z (-1) x| ≤
        36*D^((1:ℝ)/2)/t^((1:ℝ)/4)*(y-x) := by
  let L := 36*D^((1:ℝ)/2)/t^((1:ℝ)/4)
  have hd := hu.2.2.1
  have hp := hd.trans_le ht
  have h (s : ℝ) (hs : |s|=1) :
      s*hinge P r z (-1) y ≤ s*hinge P r z (-1) x + L*(y-x) := by
    have he (u : ℝ) (h : u ∈ Set.Ico x y) : s*cdf P r z (-1) u ≤ L := by
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      apply (cancellation hu (ht.trans (hx.trans h.1)) (h.2.le.trans hy)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (rpow_le_rpow hp.le (hx.trans h.1) (by norm_num))
    apply image_le_of_deriv_right_le_deriv_boundary
      (f:=fun u => s*hinge P r z (-1) u)
      (B:=fun u => s*hinge P r z (-1) x+L*(u-x))
      (continuous_const.mul (smooth_hinge P r z (-1))).continuousOn
      (fun u _ => (derivative P r z (-1) u).const_mul s) (by simp)
      (by fun_prop) _ he ⟨hxy,le_rfl⟩
    intro u _
    simpa only [mul_one] using
      ((((hasDerivAt_id' u).sub_const x).const_mul L).const_add
        (s*hinge P r z (-1) x)).hasDerivWithinAt (s:=Set.Ici u)
  change _ ≤ L*(y-x)
  rw [abs_le];constructor <;> linarith [h 1 abs_one,h (-1) (by norm_num)]

end
end JointCofactors
end
