module

public import JointCofactors.BasisData
public import JointCofactors.Kernel

/-! # A marked positive cell away from the origin -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

theorem unsigned_range (hr : admissible P r) (z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    0 ≤ unsignedCell P r z w a x y ∧ unsignedCell P r z w a x y ≤ 1 := by
  constructor
  · exact sum_nonneg fun S hs => mul_nonneg (atom_nn hr hs) (by unfold test;split <;> simp)
  · exact (sum_le_sum (fun S hs => mul_le_of_le_one_right (atom_nn hr hs)
      (show test a (label w S) x y (loc z S)≤1 by unfold test;split <;> simp))).trans_eq (atom_total P r)

theorem unsigned_shift (P Q : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    ∑ p ∈ Q,z p*r p*unsignedCell P r z w (a/w p) (x-z p) (y-z p) =
      ∑ S ∈ P.powerset,atom P r 1 S*primeCell Q r z w (a/label w S)
        (x-loc z S) (y-loc z S) := by
  simp only [unsignedCell,primeCell,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro p _
  rw [mul_left_comm]
  simp only [test,eq_div_iff_mul_eq',sub_lt_iff_lt_add,le_sub_iff_add_le,
    add_comm (loc z S),mul_comm (label w S)]

theorem unsigned_mark (hr : admissible P r) (hz : ∀ p ∈ P,0≤z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε) (hy : 0≤y) (ht : y≤4) (w : ℕ → G) (a : G) (x : ℝ) :
    x * unsignedCell P r z w a x y ≤
        8*ε + ∑ p ∈ P,z p*r p*unsignedCell P r z w (a/w p) (x-z p) (y-z p) := by
  let f (S : Finset ℕ) := test a (label w S) x y (loc z S)
  let g (p : ℕ) (S : Finset ℕ) :=
    test (a/label w S) (w p) (x-loc z S) (y-loc z S) (z p)
  have hi (p) (_ : p∈P) (S) (_ : S∈P.powerset) (h : p∉S) : f (insert p S)=g p S := by
    simp only [f,g,label,loc,prod_insert h,sum_insert h,test,sub_lt_iff_lt_add,
      le_sub_iff_add_le,eq_div_iff_mul_eq']
  have hg (p) (hp : p∈P) (S) (_ : S∈P.powerset) :
      |g p S| ≤ if loc z S ≤ y then 1 else 0 := by
    dsimp [g]
    apply (test_bound _ _ _ _ _).trans
    split_ifs <;> linarith [hz p hp]
  have h := repeat_bound (s:=1) hr abs_one hz he hε hi (fun S _ => test_bound _ _ _ _ _) hg
  have h' := (le_abs_self _).trans (h.trans
    ((mul_le_of_le_one_right (by positivity) (cdf_range hr z y).2).trans
      (show 2*ε*y≤8*ε by nlinarith)))
  rw [one_mul,sub_le_iff_le_add] at h'
  rw [unsigned_shift]
  apply le_trans _ h'
  rw [unsignedCell,mul_sum]
  apply sum_le_sum
  intro S hS
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hS)
  unfold f test
  split <;> simp_all only [mul_one,mul_zero] <;> grind

end
end JointCofactors
end
