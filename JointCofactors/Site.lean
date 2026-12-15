module

public import JointCofactors.BasisData

/-! # A Bernoulli product with a sign on each selected factor -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


variable {P S : Finset ℕ} {r z : ℕ → ℝ} {s x ε : ℝ} {p : ℕ}

theorem atom_total (P : Finset ℕ) (r : ℕ → ℝ) :
    ∑ S ∈ P.powerset,atom P r 1 S=1 := by
  simpa [atom] using (prod_add r (fun p => 1-r p) P).symm

theorem atom_nn (hr : admissible P r) (h : S ∈ P.powerset) : 0 ≤ atom P r 1 S := by
  apply mul_nonneg (prod_nonneg fun i hi => mul_nonneg zero_le_one (hr i (mem_powerset.mp h hi)).1)
  exact prod_nonneg fun i hi => sub_nonneg.mpr (hr i (mem_sdiff.mp hi).1).2

theorem atom_abs (hr : admissible P r) (hs : |s|=1) (h : S ∈ P.powerset) :
    |atom P r s S|=atom P r 1 S := by
  rw [atom,atom,abs_mul,abs_prod,abs_prod]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [abs_mul,hs,abs_of_nonneg (hr i (mem_powerset.mp h hi)).1]
  apply prod_congr rfl
  intro i hi
  exact abs_of_nonneg (sub_nonneg.mpr (hr i (mem_sdiff.mp hi).1).2)

theorem loc_nn (hz : ∀ p ∈ P,0 ≤ z p) (h : S ∈ P.powerset) : 0 ≤ loc z S :=
  sum_nonneg fun p hp => hz p (mem_powerset.mp h hp)

theorem cdf_range (hr : admissible P r) (z : ℕ → ℝ) (x : ℝ) :
    0 ≤ cdf P r z 1 x ∧ cdf P r z 1 x ≤ 1 := by
  refine ⟨sum_nonneg fun S h => mul_nonneg (atom_nn hr h) (by split <;> simp),?_⟩
  exact (sum_le_sum fun S h => mul_le_of_le_one_right (atom_nn hr h)
    (show (if loc z S ≤ x then (1:ℝ) else 0) ≤ 1 by split <;> simp)).trans_eq (atom_total P r)

theorem hinge_bound (hr : admissible P r) (hz : ∀ p ∈ P,0 ≤ z p) (hs : |s|=1) (hx : 0 ≤ x) :
    |hinge P r z s x| ≤ x*cdf P r z 1 x := by
  rw [hinge,cdf,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S h
  rw [abs_mul,atom_abs hr hs h,abs_of_nonneg (le_max_right _ _)]
  split
  · rw [mul_one,mul_comm x]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (loc_nn hz h)) hx) (atom_nn hr h)
  next h' => simp [max_eq_right (sub_nonpos.mpr (not_le.mp h').le)]

theorem atom_switch (hp : p ∈ P) (h : p ∉ S) (r : ℕ → ℝ) (s : ℝ) :
    (1-r p)*atom P r s (insert p S)=s*r p*atom P r s S := by
  have he : P \ S=insert p (P \ insert p S) := by
    ext q
    by_cases hq : q=p
    · subst q;simp [hp,h]
    simp [hq]
  rw [atom,atom,he,prod_insert h,prod_insert (by simp : p ∉ P \ insert p S)]
  ring

end
end JointCofactors
end
